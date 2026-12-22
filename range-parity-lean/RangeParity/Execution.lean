import RangeParity.RankCompression
import RangeParity.ReadOnly

/-!
# Running a dynamic machine on the deposited bits

Round j inserts the new suffix of the rank-compressed stream, then executes
the optional query. A focal state is taken between those two operations.
Only the register, the operation index and its input are passed to a tree.
The cost and write timestamps are for the analysis alone.

The interval [lo,hi) is measured in rounds. If hi = f+1 the interval stops
before the marked query in round f. Charging the full final round is safe.
-/

namespace RangeParity.Execution
open Geometry Replay Finset

structure Stream where
  B : ℕ
  ℓ : ℕ
  schedule : List Deposit
  ds : ℕ → List Deposit
  qs : ℕ → Option Point

namespace Stream
variable (s : Stream)

def deposits (j : ℕ) : List Deposit := (List.range j).flatMap s.ds

theorem deposits_succ (j : ℕ) : s.deposits (j+1) = s.deposits j ++ s.ds j := by
  simp [deposits, List.range_succ]

def points (j : ℕ) : List Point :=
  (RankCompression.stream s.B s.ℓ s.schedule (s.deposits (j+1))).drop (4*(s.deposits j).length)

theorem stream_succ (j : ℕ) :
    RankCompression.stream s.B s.ℓ s.schedule (s.deposits (j+1)) =
      RankCompression.stream s.B s.ℓ s.schedule (s.deposits j) ++ s.points j := by
  rw [points, deposits_succ, RankCompression.stream_append,
    ← RankCompression.stream_length s.B s.ℓ s.schedule (s.deposits j),
    List.drop_left]

theorem points_length (j : ℕ) : (s.points j).length = 4*(s.ds j).length := by
  have h := congrArg List.length (s.stream_succ j)
  rw [List.length_append, RankCompression.stream_length, RankCompression.stream_length,
    deposits_succ, List.length_append, Nat.mul_add] at h
  exact (Nat.add_left_cancel h).symm

theorem deposits_congr {s t : Stream} {j : ℕ} (h : ∀ r < j, s.ds r = t.ds r) :
    s.deposits j = t.deposits j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [deposits_succ, deposits_succ, ih (fun r hr => h r (Nat.lt_succ_of_lt hr)),
      h j (Nat.lt_succ_self _)]

theorem points_congr {s t : Stream} {j : ℕ} (hB : s.B = t.B) (hl : s.ℓ = t.ℓ)
    (hp : s.schedule = t.schedule) (hd : ∀ r < j+1, s.ds r = t.ds r) :
    s.points j = t.points j := by
  rw [points, points, hB, hl, hp, deposits_congr hd,
    deposits_congr (j := j) (s := s) (t := t) (fun r hr => hd r (Nat.lt_succ_of_lt hr))]

end Stream

variable {A V R U : Type}

structure State (A V R : Type) where
  mem : Memory A V
  reg : R
  cost : ℕ
  last : A → Option ℕ

/-- Trees are total on every branch and may adapt to every word returned.
The first two indices for an insertion are its round and position in that round. -/
structure Machine (A V R : Type) where
  initial : Memory A V
  register : R
  insert : ℕ → ℕ → R → Point → Tree A V R
  query : ℕ → R → Point → Tree A V (Bool × R)

variable [DecidableEq A]

/-- Execute a complete invocation. Its trace includes all writes, in order. -/
def execute : Tree A V U → Memory A V → Trace A V × U
  | .halt u, _ => ([], u)
  | .read a k, m =>
    let r := execute (k (m a)) m
    (.read a (m a) :: r.1, r.2)
  | .write a v k, m =>
    let r := execute k (put m a v)
    (.write a v :: r.1, r.2)

/-- A final query can forget the register that it would pass to a successor. -/
def output (g : U → R) : Tree A V U → Tree A V R
  | .halt u => .halt (g u)
  | .read a k => .read a (fun v => output g (k v))
  | .write a v k => .write a v (output g k)

theorem output_spec (g : U → R) (t : Tree A V U) (m : Memory A V) {n : ℕ}
    (h : (execute t m).1.length ≤ n) :
    run n (output g t) m = ⟨(execute t m).1, some (g (execute t m).2)⟩ := by
  induction t generalizing m n with
  | halt => simp [output, execute, run]
  | read a k ih =>
    cases n with
    | zero => simp [execute] at h
    | succ n =>
      simp only [execute, List.length_cons, Nat.succ_le_succ_iff] at h
      rw [output, run, ih _ _ h]
      rfl
  | write a v k ih =>
    cases n with
    | zero => simp [execute] at h
    | succ n =>
      simp only [execute, List.length_cons, Nat.succ_le_succ_iff] at h
      rw [output, run, ih _ h]
      rfl

namespace State

def log (j : ℕ) : State A V R → Trace A V → State A V R
  | x, [] => x
  | x, .read _ _ :: p => log j { x with cost := x.cost + 1 } p
  | x, .write a v :: p =>
    log j { x with mem := put x.mem a v, cost := x.cost + 1, last := put x.last a (some j) } p

def commit (j : ℕ) (x : State A V R) (g : U → R) (t : Tree A V U) :=
  let r := execute t x.mem
  { log j x r.1 with reg := g r.2 }

theorem log_cost (j : ℕ) (x : State A V R) (p : Trace A V) :
    (log j x p).cost = x.cost + p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih =>
    cases e <;> simp only [log, ih, List.length_cons] <;> omega

theorem commit_cost (j : ℕ) (x : State A V R) (g : U → R) (t : Tree A V U) :
    (commit j x g t).cost = x.cost + (execute t x.mem).1.length :=
  log_cost j x _

/-- A finite set witnesses all writes in a segment. A cell written and then
restored still carries a timestamp in the segment. -/
def Segment (lo hi : ℕ) (x y : State A V R) : Prop :=
  x.cost ≤ y.cost ∧ ∃ w : Finset A,
    w.card ≤ y.cost - x.cost ∧
    (∀ a ∉ w, y.mem a = x.mem a ∧ y.last a = x.last a) ∧
    (∀ a ∈ w, ∃ j, y.last a = some j ∧ lo ≤ j ∧ j < hi)

namespace Segment
variable {x y z : State A V R} {lo hi l h : ℕ}

omit [DecidableEq A] in
theorem refl (lo hi : ℕ) (x : State A V R) : Segment lo hi x x :=
  ⟨le_rfl, ∅, by simp⟩

omit [DecidableEq A] in
theorem widen (p : Segment lo hi x y) (hl : l ≤ lo) (hh : hi ≤ h) :
    Segment l h x y := by
  obtain ⟨hc,w,hw,hout,hin⟩ := p
  refine ⟨hc,w,hw,hout,?_⟩
  intro a ha
  obtain ⟨j,hj,h1,h2⟩ := hin a ha
  exact ⟨j,hj,hl.trans h1,h2.trans_le hh⟩

theorem trans (p : Segment lo hi x y) (q : Segment lo hi y z) : Segment lo hi x z := by
  obtain ⟨hc,w,hw,wo,wi⟩ := p
  obtain ⟨hd,v,hv,vo,vi⟩ := q
  refine ⟨hc.trans hd,w ∪ v,(card_union_le w v).trans (by omega),?_,?_⟩
  · intro a ha
    have hk := wo a (fun h => ha (mem_union_left _ h))
    have hj := vo a (fun h => ha (mem_union_right _ h))
    exact ⟨hj.1.trans hk.1, hj.2.trans hk.2⟩
  · intro a ha
    by_cases hm : a ∈ v
    · exact vi a hm
    · have h := wi a ((mem_union.mp ha).resolve_right hm)
      simpa only [(vo a hm).2] using (show ∃ j, y.last a = some j ∧ lo ≤ j ∧ j < hi from h)

omit [DecidableEq A] in
theorem reg (p : Segment lo hi x y) (r : R) : Segment lo hi x { y with reg := r } := p

end Segment

theorem log_segment (j : ℕ) (x : State A V R) (p : Trace A V) :
    Segment j (j+1) x (log j x p) := by
  induction p generalizing x with
  | nil => exact Segment.refl _ _ _
  | cons e p ih =>
    cases e with
    | read =>
      rw [log]
      refine Segment.trans ?_ (ih _)
      exact ⟨Nat.le_succ _,∅,by simp⟩
    | write a v =>
      rw [log]
      refine Segment.trans ?_ (ih _)
      refine ⟨Nat.le_succ _,{a},by simp,?_,?_⟩
      · intro b hb
        have hn : b ≠ a := by simpa using hb
        exact ⟨put_other _ _ hn,put_other _ _ hn⟩
      · intro b hb
        have he : b = a := by simpa using hb
        subst b
        exact ⟨j,put_same _ _ _,le_rfl,Nat.lt_succ_self _⟩

theorem commit_segment (j : ℕ) (x : State A V R) (g : U → R) (t : Tree A V U) :
    Segment j (j+1) x (commit j x g t) :=
  (log_segment j x (execute t x.mem).1).reg _

end State

namespace Machine
variable (M : Machine A V R) (s : Stream)

def inserts (j : ℕ) : ℕ → State A V R → List Point → State A V R
  | _, x, [] => x
  | p, x, q :: qs => inserts j (p+1) (x.commit j id (M.insert j p x.reg q)) qs

theorem inserts_segment (j p : ℕ) (x : State A V R) (ps : List Point) :
    State.Segment j (j+1) x (M.inserts j p x ps) := by
  induction ps generalizing p x with
  | nil => exact State.Segment.refl _ _ _
  | cons q qs ih =>
    rw [inserts]
    exact (State.commit_segment _ _ _ _).trans (ih _ _)

def request (j : ℕ) (r : R) (q : Point) :=
  M.query j r (RankCompression.query s.B s.ℓ s.schedule q)

/-- The same register transition and the same writes apply to any query
that precedes the marked one. -/
def finish (j : ℕ) (x : State A V R) :=
  match s.qs j with
  | none => x
  | some q => x.commit j Prod.snd (M.request s j x.reg q)

def start : ℕ → State A V R
  | 0 => ⟨M.initial, M.register, 0, fun _ => none⟩
  | j+1 => M.finish s j (M.inserts j 0 (start j) (s.points j))

def focal (f : ℕ) := M.inserts f 0 (M.start s f) (s.points f)

theorem start_succ (j : ℕ) : M.start s (j+1) = M.finish s j (M.focal s j) := rfl

theorem start_congr {s t : Stream} {j : ℕ} (hB : s.B = t.B) (hl : s.ℓ = t.ℓ)
    (hp : s.schedule = t.schedule) (hd : ∀ r < j, s.ds r = t.ds r)
    (hq : ∀ r < j, s.qs r = t.qs r) : M.start s j = M.start t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he := ih (fun r hr => hd r (Nat.lt_succ_of_lt hr))
      (fun r hr => hq r (Nat.lt_succ_of_lt hr))
    simp only [start_succ, finish, focal, he, Stream.points_congr hB hl hp hd,
      hq j (Nat.lt_succ_self _), request, hB, hl, hp]

theorem focal_congr {s t : Stream} {f : ℕ} (hB : s.B = t.B) (hl : s.ℓ = t.ℓ)
    (hp : s.schedule = t.schedule) (hd : ∀ r < f+1, s.ds r = t.ds r)
    (hq : ∀ r < f, s.qs r = t.qs r) : M.focal s f = M.focal t f := by
  rw [focal, focal, Stream.points_congr hB hl hp hd,
    M.start_congr hB hl hp (fun r hr => hd r (Nat.lt_succ_of_lt hr)) hq]

theorem before_focal (f : ℕ) : State.Segment f (f+1) (M.start s f) (M.focal s f) :=
  M.inserts_segment _ _ _ _

theorem after_focal (f : ℕ) : State.Segment f (f+1) (M.focal s f) (M.start s (f+1)) := by
  rw [start_succ, finish]
  cases s.qs f with
  | none => exact State.Segment.refl _ _ _
  | some q => exact State.commit_segment _ _ _ _

theorem segment {i j : ℕ} (h : i ≤ j) :
    State.Segment i j (M.start s i) (M.start s j) := by
  induction j, h using Nat.le_induction with
  | base => exact State.Segment.refl _ _ _
  | succ j h ih =>
    exact (ih.widen le_rfl (Nat.le_succ _)).trans
      (((M.before_focal s j).trans (M.after_focal s j)).widen h le_rfl)

theorem start_mono {i j : ℕ} (h : i ≤ j) : (M.start s i).cost ≤ (M.start s j).cost :=
  (M.segment s h).1

theorem start_zero : (M.start s 0).cost = 0 := rfl

def queryRun (f : ℕ) (q : Point) :=
  execute (M.request s f (M.focal s f).reg q) (M.focal s f).mem

def queryCost (f : ℕ) (q : Point) : ℕ := (M.queryRun s f q).1.length

def answer (f : ℕ) (q : Point) : Bool := (M.queryRun s f q).2.1

theorem query_charge {f : ℕ} {q : Point} (h : s.qs f = some q) :
    (M.start s (f+1)).cost = (M.focal s f).cost + M.queryCost s f q := by
  rw [start_succ, finish, h]
  exact State.commit_cost _ _ _ _

/-- The decoder learns only the round, register and compressed input point.
At this single invocation it discards writes after execution. -/
def algorithm (f : ℕ) (r : R) (p : Point) :=
  ReplayProgram.compress (output Prod.fst (M.query f r p))

def compressedQuery (f : ℕ) (q : Point) :=
  M.algorithm f (M.focal s f).reg (RankCompression.query s.B s.ℓ s.schedule q)

theorem readOnly (f : ℕ) (q : Point) : ReplayProgram.ReadOnly (M.compressedQuery s f q) :=
  ReplayProgram.compress_readOnly _

theorem compressed_spec (f : ℕ) (q : Point) {n : ℕ} (h : M.queryCost s f q ≤ n) :
    (run n (M.compressedQuery s f q) (M.focal s f).mem).answer = some (M.answer s f q) ∧
    (run n (M.compressedQuery s f q) (M.focal s f).mem).trace.Sublist (M.queryRun s f q).1 := by
  have hs := output_spec Prod.fst (M.request s f (M.focal s f).reg q) (M.focal s f).mem h
  have hr := ReplayProgram.compress_returns (congrArg Outcome.answer hs)
  rw [hs] at hr
  exact hr

theorem compressed_answer (f : ℕ) (q : Point) {n : ℕ} (h : M.queryCost s f q ≤ n) :
    (run n (M.compressedQuery s f q) (M.focal s f).mem).answer = some (M.answer s f q) :=
  (M.compressed_spec s f q h).1

theorem compressed_length (f : ℕ) (q : Point) (n : ℕ) :
    (run n (M.compressedQuery s f q) (M.focal s f).mem).trace.length ≤ M.queryCost s f q := by
  rcases le_total (M.queryCost s f q) n with h | h
  · exact (M.compressed_spec s f q h).2.length_le
  · exact (run_length_le _ _ _).trans h

/-- Values written during the later interval are taken from actual memory.
All others are recovered from the public history ending at lo. -/
def fallback (lo hi f : ℕ) : Memory A V := fun a =>
  match (M.focal s f).last a with
  | some j => if hi ≤ j then (M.focal s f).mem a else (M.start s lo).mem a
  | none => (M.start s lo).mem a

theorem through_focal {i f : ℕ} (h : i ≤ f) :
    State.Segment i (f+1) (M.start s i) (M.focal s f) :=
  ((M.segment s h).widen le_rfl (Nat.le_succ _)).trans
    ((M.before_focal s f).widen h le_rfl)

/-- Split before the later interval. At the boundary hi = f+1 the cut is
the instant before the focal query, so none of its writes are counted. -/
private theorem split_window {lo hi f : ℕ} (hl : lo < hi) (hh : hi ≤ f+1) :
    ∃ z : State A V R,
      State.Segment lo hi (M.start s lo) z ∧
      State.Segment hi (f+1) z (M.focal s f) ∧
      z.cost ≤ (M.start s hi).cost ∧
      (M.focal s f).cost - z.cost ≤ (M.start s (f+1)).cost - (M.start s hi).cost := by
  have hc := (M.after_focal s f).1
  rcases Nat.lt_or_eq_of_le hh with h | rfl
  · exact ⟨_,M.segment s hl.le,M.through_focal s (Nat.le_of_lt_succ h),
      le_rfl,Nat.sub_le_sub_right hc _⟩
  · exact ⟨_,M.through_focal s (Nat.le_of_lt_succ hl), State.Segment.refl _ _ _,
      hc,by simp⟩

private theorem written_before {lo hi : ℕ} {z : State A V R} (hl : lo ≤ hi)
    (h : State.Segment lo hi (M.start s lo) z) (a : A) {j : ℕ}
    (hj : z.last a = some j) : j < hi := by
  have hp := ((M.segment s (Nat.zero_le lo)).widen le_rfl hl).trans
    (h.widen (Nat.zero_le lo) le_rfl)
  obtain ⟨_,w,_,ho,hin⟩ := hp
  by_cases ha : a ∈ w
  · obtain ⟨k,hk,_,hh⟩ := hin a ha
    exact (Option.some.inj (hk.symm.trans hj)) ▸ hh
  · have he := (ho a ha).2.symm.trans hj
    contradiction

/-- Witnesses for both patch sizes. The last-write assertion and both
counting bounds are obtained from the very same execution. -/
theorem window {lo hi f : ℕ} (hl : lo < hi) (hh : hi ≤ f+1) :
    ∃ w l : Finset A,
      w.card ≤ (M.start s hi).cost - (M.start s lo).cost ∧
      l.card ≤ (M.start s (f+1)).cost - (M.start s hi).cost ∧
      (∀ a, (M.focal s f).mem a ≠ M.fallback s lo hi f a →
        a ∈ w ∧ ∃ j, (M.focal s f).last a = some j ∧ lo ≤ j ∧ j < hi) ∧
      (∀ a, M.fallback s lo hi f a ≠ (M.start s lo).mem a → a ∈ l) := by
  obtain ⟨z,hz,hlater,hc,hd⟩ := M.split_window s hl hh
  have hold := M.written_before s hl.le hz
  obtain ⟨_,w,hw,wo,wi⟩ := hz
  obtain ⟨_,l,hL,leq,lin⟩ := hlater
  have recent (a : A) (ha : a ∈ l) : M.fallback s lo hi f a = (M.focal s f).mem a := by
    obtain ⟨j,hj,hhi,_⟩ := lin a ha
    simp [fallback,hj,hhi]
  have old (a : A) (ha : a ∉ l) : M.fallback s lo hi f a = (M.start s lo).mem a := by
    rw [fallback, (leq a ha).2]
    cases hj : z.last a with
    | none => rfl
    | some j => simp [not_le.mpr (hold a hj)]
  refine ⟨w,l,hw.trans (Nat.sub_le_sub_right hc _),hL.trans hd,?_,?_⟩
  · intro a hm
    have ha : a ∉ l := fun ha => hm (recent a ha).symm
    have hb : a ∈ w := by
      by_contra hn
      exact hm ((leq a ha).1.trans ((wo a hn).1.trans (old a ha).symm))
    obtain ⟨j,hj,hlo,hhi⟩ := wi a hb
    exact ⟨hb,j,(leq a ha).2.trans hj,hlo,hhi⟩
  · intro a h
    by_contra ha
    exact h (old a ha)

theorem changed_last {lo hi f : ℕ} {a : A} (hl : lo < hi) (hh : hi ≤ f+1)
    (hne : (M.focal s f).mem a ≠ M.fallback s lo hi f a) :
    ∃ j, (M.focal s f).last a = some j ∧ lo ≤ j ∧ j < hi := by
  obtain ⟨_,_,_,_,h,_⟩ := M.window s hl hh
  exact (h a hne).2

variable [Fintype A] [DecidableEq V]

theorem changes_card {lo hi f : ℕ} (hl : lo < hi) (hh : hi ≤ f+1) :
    (univ.filter fun a => (M.focal s f).mem a ≠ M.fallback s lo hi f a).card ≤
      (M.start s hi).cost - (M.start s lo).cost := by
  obtain ⟨w,_,hw,_,h,_⟩ := M.window s hl hh
  exact (card_le_card (fun a ha => (h a (mem_filter.mp ha).2).1)).trans hw

theorem later_card {lo hi f : ℕ} (hl : lo < hi) (hh : hi ≤ f+1) :
    (univ.filter fun a => M.fallback s lo hi f a ≠ (M.start s lo).mem a).card ≤
      (M.start s (f+1)).cost - (M.start s hi).cost := by
  obtain ⟨_,l,_,hL,_,h⟩ := M.window s hl hh
  exact (card_le_card (fun a ha => h a (mem_filter.mp ha).2)).trans hL

end Machine
end RangeParity.Execution
