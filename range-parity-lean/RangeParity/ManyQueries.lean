import RangeParity.Execution

/-!
# Multiple interleaved queries per round

Each round first inserts all its points, then issues L queries in order.
The full execution retains every write and register transition. A second
machine exposes just column j. It executes earlier columns at the end of
the last insertion, and schedules later columns before the first insertion
of the next round. Only the analysis timestamps of the delayed writes move.
-/

namespace RangeParity.ManyQueries
open Geometry Replay Execution

variable {A V R U : Type}

private def bind (t : Tree A V U) (k : U → Tree A V R) : Tree A V R :=
  match t with
  | .halt u => k u
  | .read a f => .read a (fun v => bind (f v) k)
  | .write a v f => .write a v (bind f k)

variable [DecidableEq A]

private theorem log_reg (stamp : ℕ) (p : Trace A V) (y : State A V R) (r : R) :
    State.log stamp { y with reg := r } p =
      { State.log stamp y p with reg := r } := by
  induction p generalizing y with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | read => exact ih { y with cost := y.cost+1 }
    | write a v => exact ih { y with mem := put y.mem a v, cost := y.cost+1, last := put y.last a (some stamp) }

private theorem commit_bind (stamp : ℕ) (x : State A V R) (t : Tree A V U)
    (g : U → R) (k : R → Tree A V R) :
    x.commit stamp id (bind t (fun u => k (g u))) =
      (x.commit stamp g t).commit stamp id (k (x.commit stamp g t).reg) := by
  induction t generalizing x with
  | halt u =>
    simp only [bind, State.commit, execute, State.log]
    rw [log_reg stamp _ x (g u)]
  | read a f ih =>
    rw [bind]
    exact ih (x.mem a) { x with cost := x.cost+1 }
  | write a v f ih =>
    rw [bind]
    exact ih { x with mem := put x.mem a v, cost := x.cost+1, last := put x.last a (some stamp) }

/-- Writes may move to the next bookkeeping interval. Neither implementation
can inspect the write timestamps, so they are omitted from this relation. -/
private structure Same (x y : State A V R) : Prop where
  mem : x.mem = y.mem
  reg : x.reg = y.reg
  cost : x.cost = y.cost

private theorem Same.log {x y : State A V R} (h : Same x y)
    (a b : ℕ) (p : Trace A V) : Same (x.log a p) (y.log b p) := by
  induction p generalizing x y with
  | nil => exact h
  | cons e p ih =>
    cases e with
    | read => exact ih ⟨h.mem,h.reg,congrArg (·+1) h.cost⟩
    | write i v => exact ih ⟨congrArg (fun m => put m i v) h.mem,
        h.reg,congrArg (·+1) h.cost⟩

private theorem Same.commit {x y : State A V R} (h : Same x y)
    (a b : ℕ) (g : U → R) (t : R → Tree A V U) :
    Same (x.commit a g (t x.reg)) (y.commit b g (t y.reg)) := by
  have he : execute (t x.reg) x.mem = execute (t y.reg) y.mem := by rw [h.mem,h.reg]
  have hl := h.log a b (execute (t x.reg) x.mem).1
  simp only [State.commit, ← he]
  exact ⟨hl.mem, rfl, hl.cost⟩

private theorem Same.inserts {x y : State A V R} (h : Same x y)
    (M : Machine A V R) (r p : ℕ) (ps : List Point) :
    Same (M.inserts r p x ps) (M.inserts r p y ps) := by
  induction ps generalizing p x y with
  | nil => exact h
  | cons q ps ih =>
    rw [Machine.inserts, Machine.inserts]
    exact ih (h.commit r r id (fun z => M.insert r p z q)) _

abbrev Queries := ℕ → ℕ → Point

variable (M : Machine A V R) (s : Stream) (L : ℕ) (qs : Queries)

private def series (r lo : ℕ) : ℕ → R → Tree A V R
  | 0, z => .halt z
  | n+1, z =>
    bind (M.request s (r*L+lo) z (qs r lo))
      (fun u => series r (lo+1) n u.2)

private def block (r stamp lo n : ℕ) (x : State A V R) :=
  x.commit stamp id (series M s L qs r lo n x.reg)

private theorem block_zero (r stamp lo : ℕ) (x : State A V R) :
    block M s L qs r stamp lo 0 x = x := rfl

private theorem block_succ (r stamp lo n : ℕ) (x : State A V R) :
    block M s L qs r stamp lo (n+1) x =
    block M s L qs r stamp (lo+1) n
      (x.commit stamp Prod.snd (M.request s (r*L+lo) x.reg (qs r lo))) := by
  unfold block
  rw [series]
  exact commit_bind _ _ _ Prod.snd (series M s L qs r (lo+1) n)

private theorem block_add (r stamp lo a b : ℕ) (x : State A V R) :
    block M s L qs r stamp lo (a+b) x =
    block M s L qs r stamp (lo+a) b (block M s L qs r stamp lo a x) := by
  induction a generalizing x lo with
  | zero => simp only [Nat.zero_add,Nat.add_zero,block_zero]
  | succ a ih =>
    rw [Nat.succ_add, block_succ, ih, block_succ M s L qs r stamp lo a]
    rw [show lo+1+a = lo+a.succ by omega]

/-- Full state at the beginning of round r. Query number r L + k is
invoked on the rank compression of the supplied raw point qs r k. -/
def start : ℕ → State A V R
  | 0 => ⟨M.initial, M.register, 0, fun _ => none⟩
  | r+1 => block M s L qs r r 0 L (M.inserts r 0 (start r) (s.points r))

/-- Full state just before position j of round r. -/
def focal (r j : ℕ) :=
  block M s L qs r r 0 j (M.inserts r 0 (start M s L qs r) (s.points r))

def queryRun (r j : ℕ) (q : Point) :=
  let x := focal M s L qs r j
  execute (M.request s (r*L+j) x.reg q) x.mem

def queryCost (r j : ℕ) (q : Point) := (queryRun M s L qs r j q).1.length

def answer (r j : ℕ) (q : Point) := (queryRun M s L qs r j q).2.1

theorem focal_zero (r : ℕ) :
    focal M s L qs r 0 = M.inserts r 0 (start M s L qs r) (s.points r) := by
  exact block_zero _ _ _ _ _ _ _ _

theorem focal_succ (r j : ℕ) :
    focal M s L qs r (j+1) = (focal M s L qs r j).commit r Prod.snd
      (M.request s (r*L+j) (focal M s L qs r j).reg (qs r j)) := by
  unfold focal
  rw [block_add, Nat.zero_add, block_succ, block_zero]

theorem start_succ (r : ℕ) : start M s L qs (r+1) = focal M s L qs r L := rfl

theorem query_charge (r j : ℕ) :
    (focal M s L qs r (j+1)).cost = (focal M s L qs r j).cost +
      queryCost M s L qs r j (qs r j) := by
  rw [focal_succ]
  exact State.commit_cost _ _ _ _

theorem sum_queryCost_le (n : ℕ) :
    (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range L, queryCost M s L qs r j (qs r j)) ≤
      (start M s L qs n).cost := by
  induction n with
  | zero => simp [start]
  | succ r ih =>
    rw [Finset.sum_range_succ,start_succ]
    suffices ∀ k : ℕ, (start M s L qs r).cost +
        ∑ j ∈ Finset.range k, queryCost M s L qs r j (qs r j) ≤ (focal M s L qs r k).cost from
      (Nat.add_le_add_right ih _).trans (this L)
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, Nat.add_zero, focal_zero]
      exact (M.inserts_segment _ _ _ _).1
    | succ k hk =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, query_charge]
      exact Nat.add_le_add_right hk _

/-- The requests of one fixed column remain genuine external queries. -/
def column (s : Stream) (qs : Queries) (j : ℕ) : Stream :=
  { s with qs := fun r => some (qs r j) }

private def pending (j : ℕ) : ℕ → R → Tree A V R
  | 0, z => .halt z
  | r+1, z => series M s L qs r (j+1) (L-(j+1)) z

private def pre (j r p : ℕ) (z : R) : Tree A V R :=
  if p = 0 then pending M s L qs j r z else .halt z

private def post (j r p : ℕ) (z : R) : Tree A V R :=
  if p+1 = 4*s.ℓ then series M s L qs r 0 j z else .halt z

/-- The machine for column j. During insertion it has access to the
off-column inputs and the public rank dictionary. The external query
itself sees only a register and the compressed point supplied to it. -/
def focus (j : ℕ) : Machine A V R where
  initial := M.initial
  register := M.register
  query := fun r => M.query (r*L+j)
  insert := fun r p z q =>
    bind (pre M s L qs j r p z) (fun u =>
      bind (M.insert r p u q) (post M s L qs j r p))

omit [DecidableEq A] in
private theorem series_congr {s t : Stream} {qs ys : Queries} (r lo n : ℕ)
    (hb : s.B = t.B) (hl : s.ℓ = t.ℓ) (hp : s.schedule = t.schedule)
    (hq : ∀ k, lo ≤ k → k < lo+n → qs r k = ys r k) :
    series M s L qs r lo n = series M t L ys r lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [series, series, hq lo le_rfl (by omega),
      ih (lo+1) (fun k h1 h2 => hq k (by omega) (by omega))]
    simp only [Machine.request, hb, hl, hp]

omit [DecidableEq A] in
/-- The focused machine is the same for all deposited labels and all
values of the focal query column. -/
theorem focus_congr {s t : Stream} {qs ys : Queries} {j : ℕ}
    (hb : s.B = t.B) (hl : s.ℓ = t.ℓ) (hp : s.schedule = t.schedule)
    (hq : ∀ r k, k ≠ j → qs r k = ys r k) :
    focus M s L qs j = focus M t L ys j := by
  have he : pre M s L qs j = pre M t L ys j := by
    funext r p z
    cases r with
    | zero => rfl
    | succ r =>
      simp only [pre,pending,series_congr M L r (j+1) (L-(j+1)) hb hl hp
        (fun k h _ => hq r k (by omega))]
  have hf : post M s L qs j = post M t L ys j := by
    funext r p z
    simp only [post, hl, series_congr M L r 0 j hb hl hp (fun k _ h => hq r k (by omega))]
  simp only [focus,he,hf]

/-- Changing only the raw point at (r,j) leaves the entire focused state
before that query unchanged, including its timestamps and cost. -/
theorem shift {qs ys : Queries} {r j : ℕ}
    (hq : ∀ a k, (a ≠ r ∨ k ≠ j) → qs a k = ys a k) :
    (focus M s L qs j).focal (column s qs j) r =
      (focus M s L ys j).focal (column s ys j) r := by
  rw [focus_congr M L (s := s) (t := s) (ys := ys) rfl rfl rfl
    (fun a k h => hq a k (.inr h))]
  refine Machine.focal_congr _ (s := column s qs j) (t := column s ys j) rfl rfl rfl (fun _ _ => rfl) ?_
  intro a ha
  exact congrArg some (hq a j (.inl ha.ne))

theorem shift_queryRun {qs ys : Queries} {r j : ℕ}
    (hq : ∀ a k, (a ≠ r ∨ k ≠ j) → qs a k = ys a k) (q : Point) :
    (focus M s L qs j).queryRun (column s qs j) r q =
      (focus M s L ys j).queryRun (column s ys j) r q := by
  unfold Machine.queryRun
  rw [shift M s L hq]
  rfl

private theorem commit_chain (stamp : ℕ) (x : State A V R)
    (t : Tree A V R) (k : R → Tree A V R) :
    x.commit stamp id (bind t k) =
      (x.commit stamp id t).commit stamp id (k (x.commit stamp id t).reg) :=
  commit_bind stamp x t id k

private def carry (j r : ℕ) (x : State A V R) :=
  x.commit r id (pending M s L qs j r x.reg)

private def enter (j r p : ℕ) (x : State A V R) :=
  x.commit r id (pre M s L qs j r p x.reg)

private theorem enter_succ (j r p : ℕ) (x : State A V R) :
    enter M s L qs j r (p+1) x = x := by
  simp only [enter, pre, Nat.succ_ne_zero, ↓reduceIte]
  rfl

private theorem insert_spec (j r p : ℕ) (x : State A V R) (q : Point) :
    x.commit r id ((focus M s L qs j).insert r p x.reg q) =
    let y := enter M s L qs j r p x
    let z := y.commit r id (M.insert r p y.reg q)
    if p+1 = 4*s.ℓ then block M s L qs r r 0 j z else z := by
  simp only [focus, commit_chain, post, enter, block]
  split <;> rfl

private theorem inserts_spec (j r p : ℕ) (x : State A V R) (ps : List Point)
    (h : p + ps.length = 4*s.ℓ) (hn : 0 < ps.length) :
    (focus M s L qs j).inserts r p x ps =
      block M s L qs r r 0 j (M.inserts r p (enter M s L qs j r p x) ps) := by
  induction ps generalizing x p with
  | nil => simp at hn
  | cons q ps ih =>
    rw [Machine.inserts, Machine.inserts, insert_spec]
    cases ps with
    | nil =>
      rw [List.length_cons, List.length_nil] at h
      simp only [h, ↓reduceIte, Machine.inserts]
    | cons q' ps =>
      simp only [List.length_cons] at h
      simp only [if_neg (show p+1 ≠ 4*s.ℓ by omega)]
      rw [ih (p+1) _ (by simp only [List.length_cons]; omega) (by simp), enter_succ]

private theorem same_focal {j : ℕ} (hℓ : 0 < s.ℓ) (hd : ∀ r, (s.ds r).length = s.ℓ)
    (r : ℕ) (h : Same (carry M s L qs j r ((focus M s L qs j).start (column s qs j) r))
        (start M s L qs r)) :
    Same ((focus M s L qs j).focal (column s qs j) r) (focal M s L qs r j) := by
  have hp : (s.points r).length = 4*s.ℓ := by rw [s.points_length,hd]
  have he : (column s qs j).points r = s.points r := rfl
  rw [Machine.focal, he, inserts_spec M s L qs j r 0 _ _ (by omega) (by omega)]
  exact (h.inserts M r 0 (s.points r)).commit r r id (series M s L qs r 0 j)

private theorem same_start {j : ℕ} (hj : j < L)
    (hℓ : 0 < s.ℓ) (hd : ∀ r, (s.ds r).length = s.ℓ) (n : ℕ) :
    Same (carry M s L qs j n ((focus M s L qs j).start (column s qs j) n))
        (start M s L qs n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ r ih =>
    have hf := same_focal M s L qs hℓ hd r ih
    have hq : Same ((focus M s L qs j).start (column s qs j) (r+1))
        (focal M s L qs r (j+1)) := by
      rw [Machine.start_succ, focal_succ]
      exact hf.commit r r Prod.snd (fun z => M.request s (r*L+j) z (qs r j))
    have hcut : start M s L qs (r+1) =
        block M s L qs r r (j+1) (L-(j+1)) (focal M s L qs r (j+1)) := by
      have ha := block_add M s L qs r r 0 (j+1) (L-(j+1))
        (M.inserts r 0 (start M s L qs r) (s.points r))
      rw [Nat.add_sub_of_le (show j+1 ≤ L from hj), Nat.zero_add] at ha
      exact ha
    rw [hcut]
    exact hq.commit (r+1) r id (series M s L qs r (j+1) (L-(j+1)))

/-- At the exact instant of the exposed query, the actual memory, register
and total work already performed are identical. -/
theorem focus_focal {j : ℕ} (hj : j < L) (hℓ : 0 < s.ℓ)
    (hd : ∀ r, (s.ds r).length = s.ℓ) (r : ℕ) :
    let x := (focus M s L qs j).focal (column s qs j) r
    let y := focal M s L qs r j
    x.mem = y.mem ∧ x.reg = y.reg ∧ x.cost = y.cost := by
  have h := same_focal M s L qs hℓ hd r (same_start M s L qs hj hℓ hd r)
  exact ⟨h.mem,h.reg,h.cost⟩

/-- Equality holds for every point supplied to the focal machine, including
a fresh point independent of the history. -/
theorem focus_queryRun {j : ℕ} (hj : j < L) (hℓ : 0 < s.ℓ)
    (hd : ∀ r, (s.ds r).length = s.ℓ) (r : ℕ) (q : Point) :
    (focus M s L qs j).queryRun (column s qs j) r q = queryRun M s L qs r j q := by
  have h := same_focal M s L qs hℓ hd r (same_start M s L qs hj hℓ hd r)
  rw [Machine.queryRun, h.mem, h.reg]
  rfl

theorem focus_queryCost {j : ℕ} (hj : j < L) (hℓ : 0 < s.ℓ)
    (hd : ∀ r, (s.ds r).length = s.ℓ) (r : ℕ) (q : Point) :
    (focus M s L qs j).queryCost (column s qs j) r q = queryCost M s L qs r j q :=
  congrArg (fun u => u.1.length) (focus_queryRun M s L qs hj hℓ hd r q)

theorem focus_answer {j : ℕ} (hj : j < L) (hℓ : 0 < s.ℓ)
    (hd : ∀ r, (s.ds r).length = s.ℓ) (r : ℕ) (q : Point) :
    (focus M s L qs j).answer (column s qs j) r q = answer M s L qs r j q :=
  congrArg (fun u => u.2.1) (focus_queryRun M s L qs hj hℓ hd r q)

/-- The only missing work at an end-of-round boundary is the suffix of
the last round. Its nonnegative cost gives the desired inequality. -/
theorem focus_work {j : ℕ} (hj : j < L) (hℓ : 0 < s.ℓ)
    (hd : ∀ r, (s.ds r).length = s.ℓ) (n : ℕ) :
    ((focus M s L qs j).start (column s qs j) n).cost ≤ (start M s L qs n).cost := by
  rw [← (same_start M s L qs hj hℓ hd n).cost]
  exact (State.commit_segment _ _ _ _).1

/-- The unmodified full execution is also independent of the current
and future query inputs up to the moment at which it receives (r,j). -/
theorem focal_congr {qs ys : Queries} {r j : ℕ}
    (hq : ∀ a k, a < r ∨ (a = r ∧ k < j) → qs a k = ys a k) :
    focal M s L qs r j = focal M s L ys r j := by
  have hs : ∀ n ≤ r, start M s L qs n = start M s L ys n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [start, start, ih (by omega)]
      unfold block
      rw [series_congr M L n 0 L (s := s) (t := s) rfl rfl rfl
        (fun k _ _ => hq n k (.inl hn))]
  unfold focal block
  rw [hs r le_rfl, series_congr M L r 0 j (s := s) (t := s) rfl rfl rfl
    (fun k _ hk => hq r k (.inr ⟨rfl,by omega⟩))]

theorem queryRun_congr {qs ys : Queries} {r j : ℕ}
    (hq : ∀ a k, a < r ∨ (a = r ∧ k < j) → qs a k = ys a k) (q : Point) :
    queryRun M s L qs r j q = queryRun M s L ys r j q := by
  unfold queryRun
  rw [focal_congr M s L hq]

end RangeParity.ManyQueries

