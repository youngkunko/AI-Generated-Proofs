import RangeParity.Finite
import RangeParity.ReadOnly

/-! # Building finite trials from common execution histories -/
noncomputable section
namespace RangeParity.Online
open Finset Geometry Moment ExposureDigits

def uniform (T : Type) [Fintype T] [Nonempty T] : Law T where
  w _ := (Fintype.card T : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [show (Fintype.card T : ℝ) ≠ 0 by positivity]

theorem avg_uniform {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) :
    (uniform T).avg f = mean f := by simp only [Law.avg, uniform, mean, mul_sum]

def count (W d : ℕ) := d*(W^128)^d*W^128
def allowance (W d : ℕ) := d*(W^128)^d*W^123

theorem unchanged {A V : Type} [DecidableEq A] (n : ℕ) (t : Replay.Tree A V Bool)
    (mem : A → V) (ro : ReplayProgram.ReadOnly t)
    (j : ℕ) (a : A) (w : V) (hr : (Replay.run n t mem).trace[j]? = some (.read a w)) :
    w = mem a := by
  induction n generalizing t j with
  | zero => cases t <;> simp [Replay.run] at hr
  | succ n ih =>
    cases t with
    | halt => simp [Replay.run] at hr
    | write => contradiction
    | read b k =>
      cases j with
      | zero =>
        simp [Replay.run, Replay.Outcome.push] at hr
        exact hr.2.symm.trans (congrArg mem hr.1)
      | succ j => exact ih _ (ro _) j hr

variable {H : Type} [Fintype H] [Nonempty H] {E : Finset ℕ} {W ℓ q A V : ℕ}

structure Arena (H : Type) [Fintype H] [Nonempty H] (E : Finset ℕ) (W ℓ q A V : ℕ) where
  large : 2^16384 ≤ W
  even : Even W
  wide : 2 ≤ W
  card : E.card ≤ W
  sizes : ∀ i ∈ E, 8192 ≤ i ∧ i ≤ ℓ ∧ i ≤ W ∧ E.card ≤ i+1
  pair : A*V+1 ≤ 2^W
  coords : Fin (q+1) ≃ Query ℓ (W^128)
  schedule : List Deposit
  ds : H → List Deposit
  ok : ∀ x, RankCompression.Matches schedule (ds x)
  memory : H → Fin A → Fin V
  registers : H → Fin (2^W)
  tree : H → Fin (q+1) → Replay.Tree (Fin A) (Fin V) Bool
  ro : ∀ x j, ReplayProgram.ReadOnly (tree x j)
  probes : H → Fin (q+1) → ℕ
  success : H → Fin (q+1) → Bool
  returns : ∀ x j, success x j = true → probes x j ≤ W^2 →
    (Replay.run (W^2) (tree x j) (memory x)).answer =
      some (dominanceParity
        (RankCompression.query (W^128) ℓ schedule (coordinates (coords j)))
        (RankCompression.stream (W^128) ℓ schedule (ds x)))
  length : ∀ x j, (Replay.run (W^2) (tree x j) (memory x)).trace.length ≤ probes x j
  owner : H → Fin A → Option ℕ
  window : ℕ → H → ℕ
  later : ℕ → H → ℕ
  a : ℝ
  a0 : 0 ≤ a
  window_mean : ∀ i ∈ E, mean (fun x => (window i x : ℝ)) ≤ (count W i:ℝ) * W * a
  later_mean : ∀ i ∈ E, mean (fun x => (later i x : ℝ)) * (W:ℝ)^128 ≤
    (count W i:ℝ) * W * a

namespace Arena
variable (z : Arena H E W ℓ q A V)
abbrev Trial (H : Type) (q : ℕ) := H × Fin (q+1)
include z in
theorem big (i : ℕ) (hi : i ∈ E) : (W:ℝ)^256 ≤ count W i := by
  have hp : 0 < W := by have := z.wide; omega
  have hip : 1 ≤ i := le_trans (by decide : 1 ≤ 8192) (z.sizes _ hi).1
  have h : W^256 ≤ count W i := by
    unfold count
    rw [show W^256 = W^128*W^128 by ring]
    exact Nat.mul_le_mul_right _ ((le_self_pow₀ (show 1 ≤ W^128 from Nat.pow_pos hp)
      (show i ≠ 0 by omega)).trans (Nat.le_mul_of_pos_left _ hip))
  exact_mod_cast h

def okHist (x : H) : Prop := ∀ i ∈ E, z.window i x ≤ count W i * W^5 ∧
    z.later i x + 1 ≤ allowance W i

def valid (x : H) : Bool := by classical exact decide (z.okHist x)

def work : BadCharge.Work (uniform (Trial H q)) E W z.a 1 where
  size i := count W i
  window i x := z.window i x.1
  later i x := z.later i x.1
  changes i x := z.window i x.1
  patch i x := (W:ℝ) * (z.later i x.1 + 1)
  large := by exact_mod_cast (show 1 ≤ W from le_trans (by decide) z.wide)
  epochs := by exact_mod_cast z.card
  cost_nonneg := z.a0
  bits_nonneg := zero_le_one
  size_lower := z.big
  window_nonneg := by intros; positivity
  later_nonneg := by intros; positivity
  charge_changes := by intros; exact le_rfl
  charge_patch := by intros; simp
  window_bound := by
    intro i hi
    rw [avg_uniform, Batching.joint_mean]
    simp only [mean_const]
    exact z.window_mean i hi
  later_bound := by
    intro i hi
    rw [avg_uniform, Batching.joint_mean]
    simp only [mean_const]
    exact z.later_mean i hi

theorem accepted {x : H} {j : Fin (q+1)} (h : z.work.valid (x,j) = true) :
    z.valid x = true := by
  classical
  have hh : ∀ i ∈ E, z.work.ValidAt i (x,j) := of_decide_eq_true h
  unfold valid
  apply decide_eq_true
  intro i hi
  obtain ⟨ha,hb⟩ := hh i hi
  change (z.window i x:ℝ) ≤ (count W i:ℝ) * (W:ℝ)^5 at ha
  change (W:ℝ)^4 * (W * ((z.later i x:ℝ)+1)) ≤ (count W i:ℝ) at hb
  have h' : W^4 * (W * (z.later i x+1)) ≤ count W i := by exact_mod_cast hb
  have hw : 0 < W := by have := z.wide; omega
  refine ⟨by exact_mod_cast ha, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W^5 from Nat.pow_pos hw)
  rw [show W^5 * allowance W i = count W i by unfold allowance count; ring]
  exact le_trans (by ring_nf; exact le_rfl : W^5*(z.later i x+1) ≤ W^4*(W*(z.later i x+1))) h'

def result (x : H) (j : Fin (q+1)) := Replay.run (W^2) (z.tree x j) (z.memory x)
def frequency (x : H) (j : Fin (q+1)) (r : ℕ) : ℝ :=
  Mask.freq univ (fun _ : Fin (q+1) => (Fintype.card (Fin (q+1)):ℝ)⁻¹)
    (fun k => (z.result x k).request r) ((z.result x j).request r)

def accuracy := mean (fun p : Trial H q => if z.success p.1 p.2 then (1:ℝ) else 0)
def cost := mean (fun p : Trial H q => (z.probes p.1 p.2:ℝ))
def model (ha : (133:ℝ)/200 ≤ z.accuracy) : TrialsModel (Trial H q) E where
  W := W
  wide := z.wide
  epochs i hi := ⟨le_trans (by decide : 1 ≤ 8192) (z.sizes i hi).1,(z.sizes i hi).2.2.1⟩
  depths i hi := (z.sizes i hi).2.2.2
  μ := uniform _
  uniform _ := rfl
  Q p := z.probes p.1 p.2
  correct p := z.success p.1 p.2
  accurate := by rw [avg_uniform]; exact ha
  a := z.a
  ρ := 1
  work := z.work
  owner p r := ((z.result p.1 p.2).request r).bind (z.owner p.1)
  frequency p := z.frequency p.1 p.2

include z in
theorem posB : 0 < W^128 := pow_pos (by have := z.wide; omega) _

structure Cut (d : ℕ) (P : Type) where
  hi : d ∈ E
  split : H ≃ P × (Fin (count W d) → Bool)
  outside : P → List Deposit
  perm : ∀ x, (z.ds x).Perm (allEdges (W^128) d
    (cycleLabels z.posB (edgeAlphabet d (W^128)) (split x).2) ++ outside (split x).1)
  algorithm : P → Fin (2^W) → Fin (q+1) → Replay.Tree (Fin A) (Fin V) Bool
  code : ∀ x, algorithm (split x).1 (z.registers x) = z.tree x
  before : P → Fin A → Fin V
  fallback : H → Fin A → Fin V
  owns : ∀ x a, z.memory x a ≠ fallback x a → z.owner x a = some d
  touched : ∀ x, (univ.filter fun a => z.memory x a ≠ fallback x a).card ≤ z.window d x
  tail : ∀ x, (univ.filter fun a => fallback x a ≠ before (split x).1 a).card ≤ z.later d x

namespace Cut
variable {P : Type} [Fintype P] [Nonempty P] {z} {d : ℕ} (c : z.Cut d P)
abbrev Idx (H : Type) [Fintype H] := Fin (Fintype.card H - 1 + 1)

def cy : Cycle d where
  W := W
  ℓ := ℓ
  large := z.large
  even := z.even
  depth := (z.sizes d c.hi).1
  hd := (z.sizes d c.hi).2.1
  hB := z.posB
  histories := Fintype.card H - 1
  queries := q
  pub := Fintype.card P - 1
  addresses := A
  words := V
  pairSize := z.pair.trans (Nat.pow_le_pow_right (by decide)
    (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) z.wide) (by decide : 2 ≠ (0:ℕ))))
  coords := z.coords
  split := (enum H).symm.trans (c.split.trans (Equiv.prodCongr (enum P) (Equiv.refl _)))
  schedule := z.schedule
  deposits i := z.ds ((enum H).symm i)
  outside p := c.outside ((enum P).symm p)
  matchesPrefix i := z.ok _
  cycle := by
    intro i
    simpa only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.symm_apply_apply] using c.perm ((enum H).symm i)
  valid i := z.valid ((enum H).symm i)
  tree i := z.tree ((enum H).symm i)
  readOnly i := z.ro _
  memory i := z.memory ((enum H).symm i)
  fallback i := let x := (enum H).symm i
    if z.valid x then c.fallback x else z.memory x
  changes := by
    intro i
    let x := (enum H).symm i
    change (univ.filter fun a => z.memory x a ≠
      (if z.valid x then c.fallback x else z.memory x) a).card ≤ count W d * W^5
    by_cases h : z.valid x = true
    · rw [if_pos h]
      have hv : z.okHist x := by classical exact of_decide_eq_true h
      exact (c.touched x).trans (hv d c.hi).1
    · simp [h]

theorem cy_base (i : Idx H) (hv : z.valid ((enum H).symm i) = true) :
    c.cy.fallback i = c.fallback ((enum H).symm i) := if_pos hv

def patch : c.cy.Patch where
  before y := c.before ((enum P).symm y)
  stateBits := W
  pairBits := W
  limit := allowance W d - 1
  pair := z.pair
  size := by
    have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 8192) (z.sizes _ c.hi).1
    have hw : 0 < W := by have := z.wide; omega
    have h : 0 < allowance W d := by unfold allowance; positivity
    change W + W * (allowance W d - 1) ≤ d*(W^128)^d*W^124
    rw [show W + W * (allowance W d - 1) = W * allowance W d by
      rw [add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]]
    unfold allowance
    exact le_of_eq (by ring)
  state i := z.registers ((enum H).symm i)
  algorithm y := c.algorithm ((enum P).symm y)
  same := by
    intro i _
    let x := (enum H).symm i
    change c.algorithm ((enum P).symm (enum P (c.split x).1)) (z.registers x) = z.tree x
    rw [Equiv.symm_apply_apply, c.code]
  later := by
    intro i hi
    let x := (enum H).symm i
    have hx : z.okHist x := by classical exact of_decide_eq_true (show z.valid x = true from hi)
    change (univ.filter fun a => c.cy.fallback i a ≠
      c.before ((enum P).symm (enum P (c.split x).1)) a).card ≤ allowance W d - 1
    rw [c.cy_base i hi, Equiv.symm_apply_apply]
    exact (c.tail x).trans (Nat.le_sub_one_of_lt (hx d c.hi).2)

def view (ha : (133:ℝ)/200 ≤ z.accuracy) : (z.model ha).Window d where
  u := c.cy
  width := rfl
  patch := c.patch
  point := Equiv.prodCongr (enum H).symm (Equiv.refl _)
  valid i j hv := z.accepted (x := (enum H).symm i) (j := j) hv
  answer i j _ hc ht := z.returns _ j hc ht
  length i j _ := z.length _ j
  lastWrite := by
    intro i j hv r a w hr hn
    let x := (enum H).symm i
    have h := z.accepted (x := x) (j := j) hv
    have he := unchanged _ _ _ (z.ro x j) r a w hr
    rw [he, c.cy_base _ h] at hn
    change ((z.result x j).request r).bind (z.owner x) = some d
    change (z.result x j).trace[r]? = some (.read a w) at hr
    simp [Replay.Outcome.request, hr, Replay.Event.address, c.owns x a hn]
  frequency := by
    intro i j _ r a hr
    let x := (enum H).symm i
    change (z.result x j).request r = some a at hr
    change z.frequency x j r = _
    rw [frequency, hr]
    rfl

end Cut

theorem lower (ha : (133:ℝ)/200 ≤ z.accuracy) (hD : K ≤ E.card)
    (cuts : ∀ i ∈ E, ∃ P : Type, ∃ _f : Fintype P, Nonempty P ∧ Nonempty (z.Cut i P)) :
    (E.card:ℝ)^(5/3:ℝ) ≤ 200 * (K:ℝ) * (z.cost + 3*(z.a + (z.a+1))/W) := by
  have h := (z.model ha).five_thirds hD (by
    intro i hi
    obtain ⟨P, f, p, ⟨c⟩⟩ := cuts i hi
    exact ⟨c.view ha⟩)
  change _ ≤ _ * ((uniform (Trial H q)).avg _ + 3 * (z.a + 1 * (z.a + 1)) / W) at h
  rw [avg_uniform, one_mul] at h
  exact h

end Arena
end RangeParity.Online
