import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Random XOR selection and the small-selection cutoff

Use the uniform distribution on subsets of a finite set of indices. The XOR
sign of a selected family is the product of the corresponding signs. Selecting
each index independently with probability one half annihilates the correlation
of any batch containing an error. Deleting selections of size less than one
1024th of the batch changes the average by at most `(506 / 1000)^k`.
This file also gives a positive bound after averaging over a finite weighted
family of batches with the assumed regular all-correct mass.
-/

noncomputable section
namespace RangeParity.Selector

variable {I : Type*}

/-- A uniform subset has weight `2^(-|s|)`. -/
def average (s : Finset I) (f : Finset I → ℝ) : ℝ :=
  (∑ t ∈ s.powerset, f t) / 2 ^ s.card

def sign (b : Bool) : ℝ := if b then -1 else 1

/-- Product of the predicted XOR sign and the true XOR sign. -/
def correlation (pred truth : I → Bool) (t : Finset I) : ℝ :=
  (∏ i ∈ t, sign (pred i)) * (∏ i ∈ t, sign (truth i))

def correct (s : Finset I) (pred truth : I → Bool) : ℝ :=
  if ∀ i ∈ s, pred i = truth i then 1 else 0

private theorem sign_identity (a b : Bool) :
    1 + sign a * sign b = 2 * (if a = b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [sign]

theorem selector_identity (s : Finset I) (pred truth : I → Bool) :
    average s (correlation pred truth) = correct s pred truth := by
  unfold average correlation correct
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_one_add s]
  simp only [sign_identity, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

theorem sign_fold (xs : List I) (f : I → Bool) :
    sign (xs.foldr (fun i b => f i ^^ b) false) = (xs.map (fun i => sign (f i))).prod := by
  induction xs with
  | nil => simp [sign]
  | cons i xs ih => rw [List.foldr_cons, sign_xor, ih, List.map_cons, List.prod_cons]

def selectedXor (t : Finset I) (f : I → Bool) : Bool :=
  t.toList.foldr (fun i b => f i ^^ b) false

theorem xor_sign (t : Finset I) (f : I → Bool) :
    sign (selectedXor t f) = ∏ i ∈ t, sign (f i) := by
  rw [selectedXor, sign_fold, Finset.prod_map_toList]

theorem selector_xor_identity (s : Finset I) (pred truth : I → Bool) :
    average s (fun t => sign (selectedXor t pred ^^ selectedXor t truth)) =
      correct s pred truth := by
  simp only [sign_xor, xor_sign]
  exact selector_identity s pred truth

theorem correlation_abs (pred truth : I → Bool) (t : Finset I) :
    |correlation pred truth t| = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [correlation]
  | @insert i t hi ih =>
    unfold correlation at *
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_mul_mul_comm, abs_mul, ih]
    cases h₁ : pred i <;> cases h₂ : truth i <;> norm_num [sign]

/-- The exact event `|t| < |s| / 1024`, without rounded division. -/
def small (s t : Finset I) : Prop := 1024 * t.card < s.card

instance (s t : Finset I) : Decidable (small s t) :=
  inferInstanceAs (Decidable (1024 * t.card < s.card))

def discarded (s : Finset I) : ℝ :=
  average s fun t => if small s t then 1 else 0

def afterCut (s : Finset I) (pred truth : I → Bool) : ℝ :=
  average s fun t => if small s t then 0 else correlation pred truth t

/-- A deletion can lose at most its probability mass in either direction. -/
theorem deletion_error (s : Finset I) (pred truth : I → Bool) :
    |afterCut s pred truth - correct s pred truth| ≤ discarded s := by
  rw [← selector_identity s pred truth]
  unfold afterCut discarded average
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s.card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  by_cases h : small s t <;> simp [h, correlation_abs]

private theorem weight_step : (1024 : ℝ) ≤ (101 / 100 : ℝ) ^ (1024 : Nat) := by
  calc
    (1024 : ℝ) = (2 : ℝ) ^ (10 : Nat) := by norm_num
    _ ≤ ((101 / 100 : ℝ) ^ (100 : Nat)) ^ (10 : Nat) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (101 / 100 : ℝ) ^ (1024 : Nat) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)

/-- Exponential majorant of the event of a small selection. -/
private theorem small_majorant (s t : Finset I) :
    (if small s t then (1 : ℝ) else 0) ≤
    (101 / 100 : ℝ) ^ s.card * (1 / 1024 : ℝ) ^ t.card := by
  by_cases hs : small s t
  · rw [if_pos hs]
    have bound : (1024 : ℝ) ^ t.card ≤ (101 / 100 : ℝ) ^ s.card := by
      calc
        _ ≤ ((101 / 100 : ℝ) ^ (1024 : Nat)) ^ t.card :=
          pow_le_pow_left₀ (by norm_num) weight_step _
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hs)
    rw [div_pow (1 : ℝ) 1024 t.card, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact bound
  · rw [if_neg hs]
    positivity

theorem discarded_bound (s : Finset I) :
    discarded s ≤ (506 / 1000 : ℝ) ^ s.card := by
  unfold discarded average
  calc
    _ ≤ (∑ t ∈ s.powerset,
            (101 / 100 : ℝ) ^ s.card * (1 / 1024 : ℝ) ^ t.card) / 2 ^ s.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => small_majorant s t))
        (by positivity)
    _ = ((101 / 100 : ℝ) * (1 / 1024 + 1) / 2) ^ s.card := by
      have h := Finset.sum_pow_mul_eq_add_pow (1 / 1024 : ℝ) 1 s
      simp only [one_pow, mul_one] at h
      rw [← Finset.mul_sum, h, div_pow _ (2 : ℝ) s.card, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Integer-power form of the bound by `2^(-0.98 k)`. -/
theorem discarded_power_bound (s : Finset I) :
    (discarded s) ^ (50 : Nat) ≤ (1 / 2 : ℝ) ^ (49 * s.card) := by
  have hd : 0 ≤ discarded s := by
    unfold discarded average
    exact div_nonneg (Finset.sum_nonneg (fun t _ => by split <;> norm_num)) (by positivity)
  calc
    _ ≤ ((506 / 1000 : ℝ) ^ s.card) ^ (50 : Nat) :=
      pow_le_pow_left₀ hd (discarded_bound s) _
    _ ≤ _ := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem small_relative (s : Finset I) (hk : 16 ≤ s.card) :
    discarded s ≤ (58 / 100 : ℝ) ^ s.card / 4 := by
  refine (discarded_bound s).trans ?_
  have h : ((506 / 1000 : ℝ) / (58 / 100)) ^ s.card ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

section Batches

variable {Batch : Type*}

/-- `eligible` includes the regularity test and the requirement that no query
aborted. Neither test is allowed to depend on the selector. -/
def goodMass (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then correct s (pred b) (truth b) else 0)

def ideal (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then afterCut s (pred b) (truth b) else 0)

theorem ideal_error (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) :
    |ideal s batches w eligible pred truth - goodMass s batches w eligible pred truth| ≤
      discarded s := by
  unfold ideal goodMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ batches, w b * discarded s := by
      apply Finset.sum_le_sum
      intro b hb
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw b hb)]
      apply mul_le_mul_of_nonneg_left _ (hw b hb)
      cases he : eligible b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_zero]
        exact (abs_nonneg _).trans (deletion_error s (pred b) (truth b))
      | true =>
        simp only [↓reduceIte]
        exact deletion_error s (pred b) (truth b)
    _ = discarded s := by rw [← Finset.sum_mul, hn, one_mul]

/-- If the regular all-correct mass is at least half of `0.58 ^ k`, the
cutoff still leaves a positive correlation of order `2^(-O(k))`. -/
theorem ideal_lower (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    (58 / 100 : ℝ) ^ s.card / 4 ≤ ideal s batches w eligible pred truth := by
  have hh := (abs_sub_le_iff.mp (ideal_error s batches w hw hn eligible pred truth)).2
  linarith only [hh, hgood, small_relative s hk]

theorem ideal_positive (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    0 < ideal s batches w eligible pred truth :=
  lt_of_lt_of_le (by positivity) (ideal_lower s hk batches w hw hn eligible pred truth hgood)

def selected (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) (t : Finset I) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then
    (if small s t then 0 else correlation (pred b) (truth b) t) else 0)

theorem swap_averages (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) :
    average s (selected s batches w eligible pred truth) =
      ideal s batches w eligible pred truth := by
  unfold average selected ideal
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  cases he : eligible b with
  | false => simp
  | true =>
    simp only [↓reduceIte, afterCut, average, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- The absolute value may be taken after averaging over queries and before
averaging over the public selector. -/
theorem average_abs_lower (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    (58 / 100 : ℝ) ^ s.card / 4 ≤
      average s (fun t => |selected s batches w eligible pred truth t|) := by
  refine (ideal_lower s hk batches w hw hn eligible pred truth hgood).trans ?_
  rw [← swap_averages]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun _ _ => le_abs_self _)) (by positivity)

end Batches

end RangeParity.Selector
