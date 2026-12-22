import RangeParity.Moment
import RangeParity.Selector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From one correct query to a regular all-correct batch

For a fixed row `x`, the good queries form a subset of the query space.
Independent uniform queries conditioned on all succeeding are independent
uniform points in that subset. The proof below uses an explicit equivalence
of finite types and works even if a row has no good queries.

The regularity estimate is a hypothesis *only on the dense rows*. Jensen's
inequality applies to the original uniform law on rows, before the estimator
discards the others.
-/

noncomputable section
namespace RangeParity.Batching
open RangeParity.Moment Finset

variable {X Q : Type*} [Fintype X] [Fintype Q] {k : ℕ}

/-- The conditional query space for one row. -/
abbrev Good (f : Q → Bool) := {q // f q = true}

def density (f : Q → Bool) : ℝ := mean (fun q => if f q then 1 else 0)

def goodBatch (f : Q → Bool) (qs : Fin k → Q) : Prop :=
  ∀ j, f (qs j) = true

instance (f : Q → Bool) (qs : Fin k → Q) : Decidable (goodBatch f qs) :=
  inferInstanceAs (Decidable (∀ j, f (qs j) = true))

def batchMass (f : Q → Bool) (regular : (Fin k → Q) → Bool) : ℝ :=
  mean (fun qs => if goodBatch f qs ∧ regular qs = true then 1 else 0)

def conditionalRegularity (f : Q → Bool) (regular : (Fin k → Q) → Bool) : ℝ :=
  mean (fun qs : Fin k → Good f => if regular (fun j => (qs j).val) then 1 else 0)

theorem density_nonneg (f : Q → Bool) : 0 ≤ density f := by
  unfold density mean
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by split <;> norm_num))

theorem batchMass_nonneg (f : Q → Bool) (regular : (Fin k → Q) → Bool) :
    0 ≤ batchMass f regular := by
  unfold batchMass mean
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by split <;> norm_num))

/-- The event of `k` independent successes is the `k`th power of one-query success. -/
theorem all_success (f : Q → Bool) (k : ℕ) :
    mean (fun qs : Fin k → Q => if goodBatch f qs then 1 else 0) = density f ^ k := by
  rw [density, pow_mean]
  simp only [goodBatch, Finset.prod_boole, Finset.mem_univ, forall_const]

/-- Separate the event mass and the uniform conditional law without assuming
that the event has positive probability. -/
theorem mean_on_event {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (g : A → ℝ) :
    mean (fun a => if p a then g a else 0) =
      mean (fun a => if p a then 1 else 0) * mean (fun a : Subtype p => g a.val) := by
  have hs : (∑ a, if p a then g a else 0) = ∑ a : Subtype p, g a.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) g
  unfold mean
  rw [hs, Finset.sum_boole, ← Fintype.card_subtype p]
  by_cases hc : (Fintype.card (Subtype p) : ℝ) = 0
  · have hc' : Fintype.card (Subtype p) = 0 := by exact_mod_cast hc
    haveI : IsEmpty (Subtype p) := Fintype.card_eq_zero_iff.mp hc'
    simp
  · rw [mul_assoc, ← mul_assoc (Fintype.card (Subtype p) : ℝ), mul_inv_cancel₀ hc, one_mul]

def batchEquiv (f : Q → Bool) (k : ℕ) :
    {qs : Fin k → Q // goodBatch f qs} ≃ (Fin k → Good f) where
  toFun qs := fun j => ⟨qs.val j, qs.property j⟩
  invFun qs := ⟨(fun j => (qs j).val), fun j => (qs j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem batch_factor (f : Q → Bool) (regular : (Fin k → Q) → Bool) :
    batchMass f regular = density f ^ k * conditionalRegularity f regular := by
  let p : (Fin k → Q) → Prop := goodBatch f
  let g : (Fin k → Q) → ℝ := fun qs => if regular qs then 1 else 0
  have ha : batchMass f regular = mean (fun qs => if p qs then g qs else 0) := by
    unfold batchMass
    congr 1
    funext qs
    by_cases h : goodBatch f qs <;> simp [p, g, h]
  rw [ha, mean_on_event p g, ← all_success f k]
  congr 1
  unfold conditionalRegularity mean
  rw [Fintype.card_congr (batchEquiv f k)]
  congr 1
  exact Fintype.sum_equiv (batchEquiv f k) _ _ (by intro qs; rfl)

/-- Dense rows keep at least half of the all-success probability. On other
rows the omitted all-success probability is at most the threshold to power k. -/
theorem row_bound (f : Q → Bool) (regular : (Fin k → Q) → Bool)
    {threshold : ℝ} (ht : 0 ≤ threshold) (hd : threshold ≤ density f →
      (1 / 2 : ℝ) ≤ conditionalRegularity f regular) :
    density f ^ k ≤ 2 * batchMass f regular + threshold ^ k := by
  by_cases h : threshold ≤ density f
  · have hn := density_nonneg f
    have hmul := mul_le_mul_of_nonneg_left (hd h) (pow_nonneg hn k)
    rw [batch_factor]
    have hth := pow_nonneg ht k
    linarith
  · have hpow := pow_le_pow_left₀ (density_nonneg f) (le_of_not_ge h) k
    linarith only [hpow, batchMass_nonneg f regular]

theorem power_margin {k : ℕ} (hk : 16 ≤ k) :
    2 * (58 / 100 : ℝ) ^ k + (60 / 100 : ℝ) ^ k ≤ (63 / 100 : ℝ) ^ k := by
  have h₁ : ((58 / 100 : ℝ) / (63 / 100)) ^ k ≤ ((58 / 100 : ℝ) / (63 / 100)) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h₂ : ((60 / 100 : ℝ) / (63 / 100)) ^ k ≤ ((60 / 100 : ℝ) / (63 / 100)) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h : 2 * ((58 / 100 : ℝ) / (63 / 100)) ^ k +
      ((60 / 100 : ℝ) / (63 / 100)) ^ k ≤ 1 := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂) ?_
    norm_num
  rw [div_pow _ (63 / 100 : ℝ) k, div_pow _ (63 / 100 : ℝ) k,
      ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity), one_mul] at h
  exact h

/-- All row averages are uniform, including the outer average over the row.
The regularity bound is under independent uniform sampling from the successful
queries of a *single* row. -/
theorem batch_lower [Nonempty X] {k : ℕ} (hk : 16 ≤ k)
    (success : X → Q → Bool) (regular : (Fin k → Q) → Bool)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular) :
    (58 / 100 : ℝ) ^ k ≤ mean (fun x => batchMass (success x) regular) := by
  have hs' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63 / 100) hs k
  have hj := mean_pow_le (fun x => density (success x))
    (fun x => density_nonneg (success x)) k
  have hb := mean_mono (fun x => row_bound (success x) regular (by norm_num : (0 : ℝ) ≤ 60 / 100) (hr x))
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have he : mean (fun x => 2 * batchMass (success x) regular + (60 / 100 : ℝ) ^ k) =
      2 * mean (fun x => batchMass (success x) regular) + (60 / 100 : ℝ) ^ k := by
    simp only [mean, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    ring
  rw [he] at hb
  linarith only [power_margin hk, hs'.trans (hj.trans hb)]

section SelectorBridge

/-- Uniform weight for the joint row and query experiment. -/
def weight {A : Type*} [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem weight_sum {A : Type*} [Fintype A] [Nonempty A] : ∑ x : A, weight x = 1 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [weight, hc]

theorem joint_mean {A : Type*} [Fintype A] (f : X × A → ℝ) :
    mean f = mean (fun x => mean (fun a => f (x, a))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, mul_inv, mul_assoc]

variable (success : X → Q → Bool) (regular : (Fin k → Q) → Bool)
    (eligible : X × (Fin k → Q) → Bool)
    (pred truth : X × (Fin k → Q) → Fin k → Bool)

/-- The batch may abort. On a regular batch in which each individual query
succeeds, the batch must be eligible and all its output bits must be correct. -/
def Faithful : Prop :=
  ∀ x qs, goodBatch (success x) qs → regular qs = true →
    eligible (x, qs) = true ∧ ∀ j, pred (x, qs) j = truth (x, qs) j

theorem goodMass_lower (hf : Faithful success regular eligible pred truth) :
    mean (fun x => batchMass (success x) regular) ≤
      Selector.goodMass univ univ weight eligible pred truth := by
  let z : X × (Fin k → Q) → ℝ := fun b =>
    if eligible b then Selector.correct univ (pred b) (truth b) else 0
  have he : Selector.goodMass univ univ weight eligible pred truth = mean z := by
    simp only [Selector.goodMass, weight, z, mean, ← Finset.mul_sum]
  rw [he, joint_mean]
  apply mean_mono
  intro x
  apply mean_mono
  intro qs
  by_cases h : goodBatch (success x) qs ∧ regular qs = true
  · obtain ⟨ha, hb⟩ := hf x qs h.1 h.2
    simp [h, h.1, h.2, z, ha, Selector.correct, hb]
  · rw [if_neg h]
    unfold z Selector.correct
    split
    · split <;> norm_num
    · exact le_rfl

/-- Combined Jensen, independent sampling, regularity and selector bound.
Averaging takes place over all rows as well as all query tuples. -/
theorem selector_lower [Nonempty X] [Nonempty Q] (hk : 16 ≤ k)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular)
    (hf : Faithful success regular eligible pred truth) :
    3 * (58 / 100 : ℝ) ^ k / 4 ≤
      Selector.ideal univ univ weight eligible pred truth := by
  have hgood := (batch_lower hk success regular hs hr).trans
    (goodMass_lower success regular eligible pred truth hf)
  have hw : ∀ b ∈ (univ : Finset (X × (Fin k → Q))), 0 ≤ weight b := by
    intros
    unfold weight
    positivity
  have he := (abs_sub_le_iff.mp
    (Selector.ideal_error univ univ weight hw weight_sum eligible pred truth)).2
  have hcut := Selector.small_relative (univ : Finset (Fin k)) (by simpa using hk)
  simp only [Finset.card_univ, Fintype.card_fin] at hcut
  linarith only [hgood, he, hcut]

/-- A fixed row's expected signed agreement at one fixed selector. -/
def rowCorrelation (s : Finset (Fin k)) (x : X) : ℝ :=
  mean (fun qs : Fin k → Q =>
    if eligible (x, qs) then
      (if Selector.small univ s then 0 else Selector.correlation (pred (x, qs)) (truth (x, qs)) s)
    else 0)

theorem selected_mean (s : Finset (Fin k)) :
    Selector.selected univ univ weight eligible pred truth s =
      mean (rowCorrelation eligible pred truth s) := by
  unfold rowCorrelation
  let f : X × (Fin k → Q) → ℝ := fun b =>
    if eligible b then
      (if Selector.small univ s then 0 else Selector.correlation (pred b) (truth b) s)
    else 0
  refine Eq.trans (b := mean f) ?_ (joint_mean f)
  simp only [Selector.selected, weight, mean, f, ← Finset.mul_sum]

/-- The outer expectations over the fair selector and the hidden row may
take an absolute value after the query-batch average. -/
theorem selector_abs_lower [Nonempty X] [Nonempty Q] (hk : 16 ≤ k)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular)
    (hf : Faithful success regular eligible pred truth) :
    3 * (58 / 100 : ℝ) ^ k / 4 ≤
      Selector.average univ (fun s => mean (fun x => |rowCorrelation eligible pred truth s x|)) := by
  refine (selector_lower success regular eligible pred truth hk hs hr hf).trans ?_
  rw [← Selector.swap_averages]
  unfold Selector.average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  rw [selected_mean]
  exact mean_mono (fun _ => le_abs_self _)

end SelectorBridge
end RangeParity.Batching
