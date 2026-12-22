import RangeParity.ReplayCoupling
import RangeParity.Compile
import RangeParity.Encoding

/-!
# From the first replay to a public single-query program

The interpreter uses compressed query trees. Query-local writes have already
been implemented in local state. It receives a public fallback, the first
sample overlay and the marked publications. Only a test node may ask for
a changed word from the dictionary. The dictionary used in the proofs is
absent from the interpreter's inputs.
-/

noncomputable section
namespace RangeParity.ReplayProgram
open Replay Compile Finset
open scoped Classical

variable {A V Q : Type} [DecidableEq A] [DecidableEq V]

def ReadOnly : Tree A V Bool → Prop
  | .halt _ => True
  | .read _ k => ∀ w, ReadOnly (k w)
  | .write .. => False

/-- The query family is determined by the original algorithm and public
registers. Unpublished entries of word are filled with the fallback. -/
structure Header (A V Q : Type) where
  queries : Finset Q
  weight : Q → ℝ
  depth : ℕ
  tree : Q → Tree A V Bool
  base : Memory A V
  first : Memory A V
  published : ℕ → A → Bool
  word : ℕ → A → V
  threshold : ℝ

namespace Header
variable (u : Header A V Q)

/-- The enumeration is on a single locally patched memory. -/
def ask (p : Trace A V) (j : ℕ) (a : A) : Prop :=
  u.published j a = false ∧
    decide (u.threshold ≤ RangeParity.Mask.freq u.queries u.weight
      (fun q => (run u.depth (u.tree q) (patch u.first p)).request j) (some a)) = true

def charges (t : Trace A V) : Finset ℕ :=
  (range u.depth).filter fun j =>
    ∃ a w, t[j]? = some (.read a w) ∧ u.ask (t.take j) j a

/-- Only a real test uses a dictionary node. Its negative child receives
the fallback word even if a verification plan checks that occurrence. -/
def node (p : Trace A V) (a : A) (r : ℕ) (k : V → ℕ → Program A V) : Program A V :=
  if u.ask p p.length a then
    if 0 < r then .test a (fun w => k w (r-1)) (k (u.base a) (r-1))
    else .abort
  else k (u.word p.length a) r

def finish (h : ℕ) (p : Trace A V) (v : ℝ) : Program A V :=
  if (Overlay.changedSlots u.base p).card ≤ h ∧ (u.charges p).card ≤ h^2
  then .leaf v else .abort

/-- The last argument bounds the number of further tests on *every*
continuation, including a continuation with erroneous earlier replies. -/
def build (h : ℕ) (score : Bool → ℝ) :
    ℕ → Tree A V Bool → Trace A V → ℕ → Program A V
  | _, .halt b, p, _ => u.finish h p (score b)
  | _, .write .., _, _ => .abort
  | 0, .read .., _, _ => .abort
  | n+1, .read a k, p, r => u.node p a r fun w r' =>
      build h score n (k w) (p ++ [.read a w]) r'

private def Budget (mem : A → Option V) (r : ℕ) (t : Program A V) : Prop :=
  (t.tree mem).depth ≤ r ∧ (t.tree mem).Bounded

omit [DecidableEq V] in
private theorem node_budget (p : Trace A V) (a : A) (r : ℕ) (mem : A → Option V)
    (k : V → ℕ → Program A V) (ih : ∀ w t, Budget mem t (k w t)) :
    Budget mem r (u.node p a r k) := by
  rw [node]
  split
  · split
    · rename_i hr
      have hn := ih (u.base a) (r-1)
      cases hm : mem a with
      | none =>
        simp only [Budget, Program.tree, hm, Branches.Tree.depth, Branches.Tree.Bounded]
        exact ⟨by have := hn.1; omega, hn.2⟩
      | some w =>
        have hy := ih w (r-1)
        simp only [Budget, Program.tree, hm, Branches.Tree.depth, Branches.Tree.Bounded]
        exact ⟨by have := max_le hy.1 hn.1; omega, hy.2, hn.2⟩
    · exact ⟨Nat.zero_le _, trivial⟩
  · exact ih _ _

omit [DecidableEq V] in
theorem bounded (h : ℕ) (score : Bool → ℝ) (hs : ∀ b, |score b| ≤ 1)
    (mem : A → Option V) (n : ℕ) (t : Tree A V Bool) (p : Trace A V) (r : ℕ) :
    ((u.build h score n t p r).tree mem).depth ≤ r ∧
    ((u.build h score n t p r).tree mem).Bounded := by
  induction n generalizing t p r with
  | zero =>
    cases t with
    | write | read => exact ⟨Nat.zero_le _, trivial⟩
    | halt b =>
      rw [build, finish]
      split
      · exact ⟨Nat.zero_le _, hs b⟩
      · exact ⟨Nat.zero_le _, trivial⟩
  | succ n ih =>
    cases t with
    | write => exact ⟨Nat.zero_le _, trivial⟩
    | halt b =>
      rw [build, finish]
      split
      · exact ⟨Nat.zero_le _, hs b⟩
      · exact ⟨Nat.zero_le _, trivial⟩
    | read a k =>
      rw [build]
      exact u.node_budget p a r mem _ (fun w r' => ih (k w) (p ++ [Event.read a w]) r')

end Header

/-- The sender provides no word outside the publication list, and the
first overlay only contains the addresses selected by the first mask. -/
def disclose (E : Overlay.Experiment A V Bool Q) (τ : ℝ) (S : Finset (Option A)) :
    Header A V Q where
  queries := E.queries
  weight := E.weight
  depth := E.depth
  tree := E.tree
  base := E.fallback
  first := E.sample S
  published := E.published
  word j a := if E.published j a then E.memory a else E.fallback a
  threshold := τ

/-- Only the analytical tree has access to these full differences. -/
def dictionary (E : Overlay.Experiment A V Bool Q) (a : A) : Option V :=
  if E.memory a = E.fallback a then none else some (E.memory a)

variable (E : Overlay.Experiment A V Bool Q) (τ : ℝ) (S : Finset (Option A))

private def policy := localPolicy (E.sample S) E.published (E.eligible τ)
private def reply (p : Trace A V) (a : A) :=
  if policy E τ S p a then E.memory a else E.fallback a

/-- The exact word used by the ideal branch is the reply in the replay
semantics. A split on this branch consumes one observed change. -/
private theorem node_step (p : Trace A V) (a : A) (r : ℕ) (k : V → ℕ → Program A V)
    (hr : (disclose E τ S).ask p p.length a → 0 < r) :
    let y := reply E τ S p a
    let rest := if (disclose E τ S).ask p p.length a then r-1 else r
    let t := ((disclose E τ S).node p a r k).tree (dictionary E)
    let t' := (k y rest).tree (dictionary E)
    t.result = t'.result ∧ t.needed ≤ t'.needed + (if y ≠ E.fallback a then 1 else 0) := by
  let Atest := (disclose E τ S).ask p p.length a
  have ha : Atest ↔ E.published p.length a = false ∧
      E.eligible τ (patch (E.sample S) p) p.length a = true := Iff.rfl
  dsimp only
  rw [Header.node]
  by_cases ht : (disclose E τ S).ask p p.length a
  · rw [if_pos ht, if_pos (hr ht), if_pos ht]
    have hy : reply E τ S p a = E.memory a := by
      simp [reply, policy, localPolicy, (ha.mp ht).2]
    rw [hy, Program.tree, dictionary]
    by_cases hd : E.memory a = E.fallback a
    · simp [hd, Branches.Tree.result, Branches.Tree.needed, disclose]
    · simp [hd, Branches.Tree.result, Branches.Tree.needed]
  · rw [if_neg ht, if_neg ht]
    have hy : reply E τ S p a = (disclose E τ S).word p.length a := by
      cases hp : E.published p.length a with
      | true => simp [reply, policy, localPolicy, disclose, hp]
      | false =>
        have hn : E.eligible τ (patch (E.sample S) p) p.length a = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => ht (ha.mpr ⟨hp,h⟩)
        change reply E τ S p a = if E.published p.length a then E.memory a else E.fallback a
        simp [reply, policy, localPolicy, hp, hn]
    rw [hy]
    exact ⟨rfl, Nat.le_add_right _ _⟩

private def past (s : Finset ℕ) (j : ℕ) := (s.filter (· < j)).card

private theorem past_le (s : Finset ℕ) (j : ℕ) : past s j ≤ s.card :=
  card_le_card (filter_subset _ _)

private theorem past_step (s : Finset ℕ) (j : ℕ) :
    past s (j+1) = past s j + (if j ∈ s then 1 else 0) := by
  unfold past
  by_cases hj : j ∈ s
  · have he : s.filter (· < j+1) = insert j (s.filter (· < j)) := by
      ext i
      simp only [mem_filter, mem_insert]
      by_cases h : i = j
      · simp [h,hj]
      · simp [h, show i < j+1 ↔ i < j by omega]
    rw [he, card_insert_of_notMem (by simp), if_pos hj]
  · have he : s.filter (· < j+1) = s.filter (· < j) := by
      ext i
      simp only [mem_filter]
      by_cases h : i = j
      · simp [h,hj]
      · simp [show i < j+1 ↔ i < j by omega]
    rw [he, if_neg hj, Nat.add_zero]

omit [DecidableEq V] in
private theorem current_test (q : Q) (p u : Trace A V) (a : A) (w : V)
    (h : (E.simulated τ q S).trace = p ++ .read a w :: u) (hj : p.length < E.depth) :
    p.length ∈ E.tests τ q S ↔ (disclose E τ S).ask p p.length a := by
  have hget : (E.simulated τ q S).trace[p.length]? = some (.read a w) := by
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have ht : (E.simulated τ q S).trace.take p.length = p := by
    rw [h, List.take_append_of_le_length le_rfl, List.take_length]
  change _ ↔ E.published p.length a = false ∧
    E.eligible τ (patch (E.sample S) p) p.length a = true
  simp [Overlay.Experiment.tests, hj, hget, ht]

omit [DecidableEq V] in
private theorem current_change (q : Q) (p u : Trace A V) (a : A) (w : V)
    (h : (E.simulated τ q S).trace = p ++ .read a w :: u) :
    p.length ∈ Overlay.changedSlots E.fallback (E.simulated τ q S).trace ↔
      w ≠ E.fallback a := by
  have hget : (E.simulated τ q S).trace[p.length]? = some (.read a w) := by
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hl : p.length < (E.simulated τ q S).trace.length := by simp [h]
  simp only [Overlay.changedSlots, mem_filter, mem_range, hl, true_and, hget]
  simp

private theorem finish_spec (q : Q) (h cap : ℕ) (score : Bool → ℝ) (p : Trace A V)
    (b : Bool) (hp : (E.simulated τ q S).trace = p)
    (hb : (E.simulated τ q S).answer = some b) (hc : S.card ≤ cap) :
    let t := ((disclose E τ S).finish h p (score b)).tree (dictionary E)
    t.result = (E.cappedAnswer τ h cap q S).map score ∧
    (t.result ≠ none → t.needed +
      past (Overlay.changedSlots E.fallback (E.simulated τ q S).trace) p.length ≤ h) := by
  have eq : (disclose E τ S).charges p = E.tests τ q S := by
    rw [← hp]
    rfl
  dsimp only
  rw [Header.finish, eq]
  change ((if (Overlay.changedSlots E.fallback p).card ≤ h ∧
    (E.tests τ q S).card ≤ h^2 then Program.leaf (score b) else Program.abort).tree
    (dictionary E)).result = _ ∧ _
  simp only [Overlay.Experiment.cappedAnswer, hp, hb, hc, true_and]
  change _ ∧ (((if (Overlay.changedSlots E.fallback p).card ≤ h ∧
    (E.tests τ q S).card ≤ h^2 then Program.leaf (score b) else Program.abort).tree
    (dictionary E)).result ≠ none → _)
  by_cases hy : (Overlay.changedSlots E.fallback p).card ≤ h ∧ (E.tests τ q S).card ≤ h^2
  · simp only [show (disclose E τ S).base = E.fallback from rfl, if_pos hy,
      Program.tree, Branches.Tree.needed, Nat.zero_add]
    exact ⟨rfl, fun _ => (past_le _ _).trans hy.1⟩
  · simp [hy, Program.tree, Branches.Tree.result]

/-- Along the actual branch the remaining test budget equals the cap minus
the earlier tests. Each positive reply on that branch is witnessed by a
different changed read slot. -/
private theorem run_from (q : Q) (h cap : ℕ) (score : Bool → ℝ) (hc : S.card ≤ cap)
    (n : ℕ) (t : Tree A V Bool) (p : Trace A V) (r : ℕ) (hro : ReadOnly t)
    (hlen : p.length + n ≤ E.depth)
    (ht : (E.simulated τ q S).trace = p ++
      (drive (policy E τ S) n t E.memory E.fallback p).trace)
    (hb : (E.simulated τ q S).answer =
      (drive (policy E τ S) n t E.memory E.fallback p).answer)
    (hr : past (E.tests τ q S) p.length + r = h^2) :
    let z := ((disclose E τ S).build h score n t p r).tree (dictionary E)
    z.result = (E.cappedAnswer τ h cap q S).map score ∧
    (z.result ≠ none → z.needed +
      past (Overlay.changedSlots E.fallback (E.simulated τ q S).trace) p.length ≤ h) := by
  induction n generalizing t p r with
  | zero =>
    cases t with
    | write => exact False.elim hro
    | halt b =>
      simp only [drive, List.append_nil] at ht hb
      exact finish_spec E τ S q h cap score p b ht hb hc
    | read a k =>
      change (E.simulated τ q S).answer = none at hb
      simp [Header.build, Program.tree, Branches.Tree.result,
        Overlay.Experiment.cappedAnswer, hb]
  | succ n ih =>
    cases t with
    | write => exact False.elim hro
    | halt b =>
      simp only [drive, List.append_nil] at ht hb
      exact finish_spec E τ S q h cap score p b ht hb hc
    | read a k =>
      let y := reply E τ S p a
      let p' := p ++ [Event.read a y]
      let out := drive (policy E τ S) n (k y) E.memory E.fallback p'
      change (E.simulated τ q S).trace = p ++ Event.read a y :: out.trace at ht
      change (E.simulated τ q S).answer = out.answer at hb
      have hn : p'.length = p.length + 1 := by simp [p']
      have htest := current_test E τ S q p out.trace a y ht (by omega)
      have hchanged := current_change E τ S q p out.trace a y ht
      by_cases hroom : (disclose E τ S).ask p p.length a → 0 < r
      · let r' := if (disclose E τ S).ask p p.length a then r-1 else r
        have hr' : past (E.tests τ q S) p'.length + r' = h^2 := by
          rw [hn, past_step]
          by_cases hq : (disclose E τ S).ask p p.length a
          · have := hroom hq
            simp only [r', if_pos hq, if_pos (htest.mpr hq)]
            omega
          · simp only [r', if_neg hq, if_neg (mt htest.mp hq), Nat.add_zero, hr]
        have ht' : (E.simulated τ q S).trace = p' ++ out.trace := by
          rw [ht]
          simp [p']
        have hs := ih (k y) p' r' (hro y) (by omega) ht' hb hr'
        let f := fun w r₁ => (disclose E τ S).build h score n (k w) (p ++ [Event.read a w]) r₁
        have step := node_step E τ S p a r f hroom
        let t₀ := ((disclose E τ S).node p a r f).tree (dictionary E)
        let t₁ := (f y r').tree (dictionary E)
        change t₀.result = t₁.result ∧
          t₀.needed ≤ t₁.needed + (if y ≠ E.fallback a then 1 else 0) at step
        rw [Header.build]
        refine ⟨step.1.trans hs.1, fun hne => ?_⟩
        have hc' := hs.2 (fun hz => hne (step.1.trans hz))
        change t₁.needed + past (Overlay.changedSlots E.fallback
          (E.simulated τ q S).trace) p'.length ≤ h at hc'
        rw [hn, past_step] at hc'
        change t₀.needed + past (Overlay.changedSlots E.fallback
          (E.simulated τ q S).trace) p.length ≤ h
        have heq : (if p.length ∈ Overlay.changedSlots E.fallback
              (E.simulated τ q S).trace then 1 else 0) =
            (if y ≠ E.fallback a then 1 else 0) :=
          if_congr hchanged rfl rfl
        rw [heq] at hc'
        omega
      · have hyes : (disclose E τ S).ask p p.length a := by
          by_contra hno
          exact hroom (fun h => (hno h).elim)
        have hzero : ¬ 0 < r := fun h => hroom (fun _ => h)
        have hpast := past_le (E.tests τ q S) (p.length+1)
        rw [past_step, if_pos (htest.mpr hyes)] at hpast
        have hlong : ¬ (E.tests τ q S).card ≤ h^2 := by omega
        simp [Header.build, Header.node, hyes, hzero, Program.tree,
          Branches.Tree.result, Overlay.Experiment.cappedAnswer, hlong]

def score (flag outside answer : Bool) : ℝ :=
  if flag then Selector.sign answer * Selector.sign outside else 1

theorem score_bound (flag outside answer : Bool) : |score flag outside answer| ≤ 1 := by
  cases flag <;> cases outside <;> cases answer <;> norm_num [score, Selector.sign]

/-- For a fixed outer query family and outside parity, these are all
the inputs needed for constructing the program. A rejected header has
no contents. -/
def program (h : ℕ) (outside : Q → Bool) (u : Option (Header A V Q))
    (flag : Bool) (q : Q) : Program A V :=
  match u with
  | none => .abort
  | some data => data.build h (score flag (outside q)) data.depth (data.tree q) [] (h^2)

private theorem active_spec (q : Q) (h cap : ℕ) (hc : S.card ≤ cap)
    (outside : Q → Bool) (flag : Bool) (ho : ReadOnly (E.tree q)) :
    let z := program h outside (some (disclose E τ S)) flag q
    Program.Within (dictionary E) (h^2) h z ∧
      (z.tree (dictionary E)).result =
        (E.cappedAnswer τ h cap q S).map (score flag (outside q)) := by
  have hproof := run_from E τ S q h cap (score flag (outside q)) hc E.depth
    (E.tree q) [] (h^2) ho (by simp) rfl rfl (by simp [past])
  have hd := (disclose E τ S).bounded h _ (score_bound flag (outside q))
    (dictionary E) E.depth (E.tree q) [] (h^2)
  refine ⟨⟨hd.1, hd.2, fun hne => ?_⟩, hproof.1⟩
  exact (Nat.le_add_right _ _).trans (hproof.2 hne)

end RangeParity.ReplayProgram

namespace RangeParity.FirstMask.ReplayData
open ReplayProgram Compile
variable {k c : ℕ} (z : ReplayData k c)

/-- Only the public fields of a non-aborted row are exposed. -/
def publicHeader (x : z.experiment.X) :
    Option (ReplayProgram.Header z.Address (Fin z.words) z.Query) :=
  let y := z.enumerate.symm x
  let S := z.sample y.1 y.2
  if z.valid y.1 = true ∧ S.card ≤ z.cap then
    some (disclose (z.source y.1) z.τ S)
  else none

/-- The dictionary is used only in the full-information specification.
The implementation samples it in the separate verification step. -/
def mem (x : z.experiment.X) : z.Address → Option (Fin z.words) :=
  dictionary (z.source (z.enumerate.symm x).1)

/-- This function factors through publicHeader. In particular two equal
headers give identical programs for all flags and all queries. -/
def ts (outside : z.Query → Bool) (x : z.experiment.X) :
    Bool → z.Query → Program z.Address (Fin z.words) :=
  program c outside (z.publicHeader x)

theorem ts_spec (outside : z.Query → Bool) (x : z.experiment.X)
    (flag : Bool) (q : z.Query) (ho : ReadOnly (z.tree (z.enumerate.symm x).1 q)) :
    Program.Within (z.mem x) (c^2) c (z.ts outside x flag q) ∧
      ((z.ts outside x flag q).tree (z.mem x)).result =
        (z.answer x q).map (score flag (outside q)) := by
  let i := (z.enumerate.symm x).1
  let S := z.sample i (z.enumerate.symm x).2
  by_cases ha : z.valid i = true ∧ S.card ≤ z.cap
  · have hp : z.publicHeader x = some (disclose (z.source i) z.τ S) := if_pos ha
    have he : z.answer x q = (z.source i).cappedAnswer z.τ c z.cap q S :=
      if_pos ha.1
    rw [ts, hp, he]
    exact ReplayProgram.active_spec (z.source i) z.τ S q c z.cap ha.2 outside flag ho
  · have hp : z.publicHeader x = none := if_neg ha
    have he : z.answer x q = none := by
      change z.response i q S = none
      by_cases hv : z.valid i = true
      · have hc : ¬ S.card ≤ z.cap := fun hc => ha ⟨hv, hc⟩
        simp [response, hv, Overlay.Experiment.cappedAnswer, hc]
      · simp [response, hv]
    rw [ts, hp, he]
    exact ⟨⟨Nat.zero_le _, trivial, fun _ => Nat.zero_le _⟩, rfl⟩

theorem ts_within (outside : z.Query → Bool) (x : z.experiment.X)
    (flag : Bool) (q : z.Query) (ho : ReadOnly (z.tree (z.enumerate.symm x).1 q)) :
    Program.Within (z.mem x) (c^2) c (z.ts outside x flag q) :=
  (z.ts_spec outside x flag q ho).1

theorem ts_ideal (outside : z.Query → Bool) (x : z.experiment.X)
    (flag : Bool) (q : z.Query) (ho : ReadOnly (z.tree (z.enumerate.symm x).1 q)) :
    ((z.ts outside x flag q).tree (z.mem x)).ideal =
      if z.experiment.returns x q then
        (if flag then Selector.sign (z.experiment.guess x q) * Selector.sign (outside q)
         else 1)
      else 0 := by
  rw [Branches.Tree.ideal, (z.ts_spec outside x flag q ho).2]
  change ((z.answer x q).map (score flag (outside q))).getD 0 =
    if (z.answer x q).isSome then
      (if flag then Selector.sign ((z.answer x q).getD false) * Selector.sign (outside q)
       else 1)
    else 0
  cases z.answer x q <;> rfl

/-- The second-mask support is bounded by the same number of changes as
the first-mask support. -/
theorem mem_card (x : z.experiment.X) :
    (Encoding.support (z.mem x)).card ≤ z.maxChanges := by
  let i := (z.enumerate.symm x).1
  apply le_trans _ (z.supportBound i)
  apply Finset.card_le_card
  intro a ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
  have hmem := (Encoding.mem_support (z.mem x) a).mp ha
  change (z.source i).memory a = (z.source i).fallback a at he
  exact hmem (if_pos he)

variable {P H : Type}

/-- Direct interface for a public parameter and a finite header alphabet.
The reader reconstructs the published information, not the dictionary. -/
def play (reader : P → H → Option (ReplayProgram.Header z.Address (Fin z.words) z.Query))
    (outside : P → z.Query → Bool) (u : P) (msg : H) :
    Bool → z.Query → Program z.Address (Fin z.words) :=
  program c (outside u) (reader u msg)

theorem play_within
    (reader : P → H → Option (ReplayProgram.Header z.Address (Fin z.words) z.Query))
    (outside : P → z.Query → Bool) (x : z.experiment.X) (u : P) (msg : H)
    (hr : reader u msg = z.publicHeader x)
    (flag : Bool) (q : z.Query) (ho : ReadOnly (z.tree (z.enumerate.symm x).1 q)) :
    Program.Within (z.mem x) (c^2) c (z.play reader outside u msg flag q) := by
  rw [play, hr]
  exact z.ts_within (outside u) x flag q ho

theorem play_ideal
    (reader : P → H → Option (ReplayProgram.Header z.Address (Fin z.words) z.Query))
    (outside : P → z.Query → Bool) (x : z.experiment.X) (u : P) (msg : H)
    (hr : reader u msg = z.publicHeader x)
    (flag : Bool) (q : z.Query) (ho : ReadOnly (z.tree (z.enumerate.symm x).1 q)) :
    ((z.play reader outside u msg flag q).tree (z.mem x)).ideal =
      if z.experiment.returns x q then
        (if flag then Selector.sign (z.experiment.guess x q) * Selector.sign (outside u q)
         else 1)
      else 0 := by
  rw [play, hr]
  exact z.ts_ideal (outside u) x flag q ho

end RangeParity.FirstMask.ReplayData
