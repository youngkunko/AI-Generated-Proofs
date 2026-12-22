import RangeParity.FirstReplay
import RangeParity.UniformMask
import RangeParity.FirstMask
import Mathlib.Data.Fintype.EquivFin

/-!
# Constructing the first-mask certificate

The input is a finite family of capped query programs, actual and fallback
memories and correct target bits. Histories and queries are uniform. A row
adds a uniform public digit vector, independent of the history. We build
the experiment and derive both marginals, the prefix budgets and faithful
replay. In particular no success rate or mask approximation is an input.
-/

noncomputable section
namespace RangeParity.FirstMask
open Finset Moment Batching

/-- The two Boolean cutoffs are the global history check and the bound on
the actual query cost. Input histories failing the first check can have
dummy programs and equal memories. All histories stay in the uniform law. -/
structure ReplayData (k c : ℕ) where
  histories : ℕ
  queries : ℕ
  addresses : ℕ
  words : ℕ
  digits : ℕ
  depth : ℕ
  vertices : ℕ
  vertex : Fin depth → Fin (queries+1) → Fin vertices
  fibers : ∀ l a, k * (univ.filter fun q => vertex l q = a).card ≤
    Fintype.card (Fin (queries+1))
  valid : Fin (histories+1) → Bool
  short : Fin (histories+1) → Fin (queries+1) → Bool
  target : Fin (histories+1) → Fin (queries+1) → Bool
  tree : Fin (histories+1) → Fin (queries+1) →
    Replay.Tree (Fin addresses) (Fin words) Bool
  memory : Fin (histories+1) → Fin addresses → Fin words
  fallback : Fin (histories+1) → Fin addresses → Fin words
  T : ℕ
  H : ℝ
  s : ℝ
  U : ℝ
  cap : ℕ
  hs : 0 < s
  hU : 2 ≤ U
  time : (T : ℝ) ≤ U^2
  maxChanges : ℕ
  size : (maxChanges : ℝ) ≤ s * U^4
  supportBound : ∀ i,
    (univ.filter fun a => memory i a ≠ fallback i a).card ≤ maxChanges
  room : (1 + (Fintype.card (Fin (digits+2)) : ℝ)⁻¹)^maxChanges / 2^(cap+1) ≤ 1/400

namespace ReplayData
variable {k c : ℕ} (z : ReplayData k c)

abbrev History := Fin (z.histories+1)
abbrev Query := Fin (z.queries+1)
abbrev Address := Fin z.addresses
abbrev Digit := Fin (z.digits+2)
abbrev Seed := Option z.Address → z.Digit

def p := (Fintype.card z.Digit : ℝ)⁻¹
def τ := z.p^c / (z.s * z.U^16)
def L := z.τ * z.p^c / z.U^16

theorem p_pos : 0 < z.p := by unfold p; positivity
theorem p_le : z.p ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast (Fintype.card_pos (α := z.Digit))

/-- No unknown change set or publication oracle is supplied. -/
def source (i : z.History) : Overlay.Experiment z.Address (Fin z.words) Bool z.Query :=
  let E : Overlay.Experiment z.Address (Fin z.words) Bool z.Query :=
    { queries := univ
      weight := fun _ => (Fintype.card z.Query : ℝ)⁻¹
      depth := z.T
      tree := z.tree i
      memory := z.memory i
      fallback := z.fallback i
      changes := univ.filter fun a => z.memory i a ≠ z.fallback i a
      published := fun _ _ => false }
  E.publish z.H

theorem published (i : z.History) : (z.source i).Publishes z.H := by
  unfold source
  exact Overlay.Experiment.publish_spec _ _

def good (i : z.History) (q : z.Query) : Bool :=
  z.valid i && z.short i q && (z.source i).retained z.L z.H c q (z.target i q)

/-- The mass to identify with the retained trials in a dynamic run. -/
def mass : ℝ := mean fun i => density (z.good i)

/-- Zero digits select addresses. The unused digit at the null symbol is
independent and never contributes to the support. -/
def sample (i : z.History) (t : z.Seed) : Finset (Option z.Address) :=
  Mask.draw 0 t (z.source i).support

def response (i : z.History) (q : z.Query) (S : Finset (Option z.Address)) : Option Bool :=
  if z.valid i then (z.source i).cappedAnswer z.τ c z.cap q S else none

def rows := Fintype.card (z.History × z.Seed) - 1

def enumerate : (z.History × z.Seed) ≃ Fin (z.rows+1) :=
  Fintype.equivFinOfCardEq (by
    unfold rows
    have h := Fintype.card_pos (α := z.History × z.Seed)
    omega)

def answer (x : Fin (z.rows+1)) (q : z.Query) :=
  let y := z.enumerate.symm x
  z.response y.1 q (z.sample y.1 y.2)

/-- The first-mask experiment has a single row for a whole batch. -/
def experiment : Experiment k where
  rows := z.rows
  queries := z.queries
  depth := z.depth
  vertices := z.vertices
  vertex := z.vertex
  fibers := z.fibers
  returns x q := (z.answer x q).isSome
  guess x q := (z.answer x q).getD false
  target x q := z.target (z.enumerate.symm x).1 q

/-- Canonical representative of all seeds with the same active sample.
The coupling equates the success rate, without needing the row map to
be surjective. -/
def row (i : z.History) (S : Finset (Option z.Address)) : z.experiment.X :=
  z.enumerate (i, fun a => if a ∈ S then 0 else ⟨1, by omega⟩)

def ok (i : z.History) (q : z.Query) (S : Finset (Option z.Address)) :=
  (z.response i q S).isSome && ((z.response i q S).getD false == z.target i q)

theorem success_seed (i : z.History) (t : z.Seed) (q : z.Query) :
    z.experiment.success (z.enumerate (i,t)) q = z.ok i q (z.sample i t) := by
  simp [Experiment.success, experiment, answer, ok]

theorem success_row {i : z.History} {S : Finset (Option z.Address)}
    (hS : S ⊆ (z.source i).support) (q : z.Query) :
    z.experiment.success (z.row i S) q = z.ok i q S := by
  let t : z.Seed := fun a => if a ∈ S then 0 else ⟨1, by omega⟩
  have he : z.sample i t = S := by
    ext a
    by_cases ha : a ∈ S
    · simp [sample, Mask.draw, t, ha, hS ha]
    · simp [sample, Mask.draw, t, ha]
  exact (z.success_seed i t q).trans (congrArg (z.ok i q) he)

theorem mass_eq : z.mass = ∑ i : z.History, (Fintype.card z.History : ℝ)⁻¹ *
    ∑ q ∈ (z.source i).queries, (z.source i).weight q *
      (if z.good i q then 1 else 0) := by
  simp only [mass, density, mean, mul_sum]
  rfl

/-- A uniform digit vector gives the coupling's masked success law for a
fixed input history and a fixed query. -/
theorem query_rate (i : z.History) (q : z.Query) :
    mean (fun t : z.Seed => if z.experiment.success (z.enumerate (i,t)) q then 1 else 0) =
    Mask.expect z.p (z.source i).support.toList
      (fun S => if z.experiment.success (z.row i S) q then 1 else 0) := by
  have hu := Mask.uniform_seed (0 : z.Digit) (z.source i).support.nodup_toList
    (fun S => if z.ok i q S then 1 else 0)
  rw [Finset.toList_toFinset] at hu
  simp only [success_seed]
  refine hu.trans ?_
  apply Mask.expect_congr
  intro S hS
  rw [Finset.toList_toFinset] at hS
  rw [z.success_row hS q]

theorem rate_eq : z.experiment.rate = ∑ i : z.History, (Fintype.card z.History : ℝ)⁻¹ *
    Mask.eventProb z.p (z.source i).support.toList (z.source i).queries
      (z.source i).weight (fun q S => z.experiment.success (z.row i S) q) := by
  unfold Experiment.rate
  rw [← mean_equiv z.enumerate, joint_mean]
  unfold mean at *
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply congrArg ((Fintype.card z.History : ℝ)⁻¹ * ·)
  change mean (fun t : z.Seed => density (z.experiment.success (z.enumerate (i,t)))) = _
  unfold density
  rw [mean_comm]
  simp_rw [query_rate]
  rw [mean, mul_sum]
  rfl

/-- Direct constructor. The numerical cap slack and the size and time
bounds in ReplayData suffice. No marginal, prefix, or replay hypothesis
is passed to this definition. -/
def toCoupling : Coupling z.experiment z.mass c where
  histories := z.histories+1
  addresses := z.addresses
  words := z.words
  law _ := (Fintype.card z.History : ℝ)⁻¹
  law_nonneg _ := by positivity
  law_sum := by
    have hn : (Fintype.card z.History : ℝ) ≠ 0 := by positivity
    change (∑ _ : z.History, (Fintype.card z.History : ℝ)⁻¹) = 1
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  source := z.source
  row := z.row
  good := z.good
  p := z.p
  s := z.s
  U := z.U
  hp := z.p_pos
  hp' := z.p_le
  hs := z.hs
  hU := z.hU
  cap := z.cap
  room i := by
    have hsize : (z.source i).support.toList.length ≤ z.maxChanges := by
      rw [Finset.length_toList]
      exact Finset.card_image_le.trans (z.supportBound i)
    apply le_trans _ z.room
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right z.p_pos.le) hsize) (by positivity)
  weights _ _ _ := by change 0 ≤ (Fintype.card z.Query : ℝ)⁻¹; positivity
  normalized _ := by
    have hn : (Fintype.card z.Query : ℝ) ≠ 0 := by positivity
    change (∑ _ : z.Query, (Fintype.card z.Query : ℝ)⁻¹) = 1
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  changes i a h := Finset.mem_filter.mpr ⟨mem_univ _, h⟩
  size i := (Nat.cast_le.mpr (z.supportBound i)).trans z.size
  time _ := z.time
  budget i q _ hg := by
    simp only [good, Bool.and_eq_true] at hg
    exact (z.source i).retained_budget hg.2
  mass_eq := z.mass_eq
  rate_eq := z.rate_eq
  faithful i q _ S hS hg he ht hc := by
    simp only [good, Bool.and_eq_true] at hg
    have hr := (z.source i).faithful (z.published i) hg.2 he ht hc
    change (z.source i).cappedAnswer z.τ c z.cap q S = some (z.target i q) at hr
    rw [z.success_row hS q]
    simp [ok, response, hg.1.1, hr]

theorem preserve : z.mass ≤ z.experiment.rate + 1/200 :=
  z.toCoupling.preserve

end ReplayData
end RangeParity.FirstMask

