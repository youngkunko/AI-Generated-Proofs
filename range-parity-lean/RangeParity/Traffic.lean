import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Pointwise traffic of one truncated query

Fix the trace before averaging over queries. The scale can have extra gaps
beyond the basic spacing of 128, accounting for the depth factor in the epoch
size. Test occurrences use slot indices, so two requests at the same address
can both be counted. For changes keep one slot per distinct changed address.
-/

namespace RangeParity.Traffic

open Finset

/-- A window on the integer logarithmic scale. -/
def InWindow (h : ℕ) (center value : ℤ) : Prop :=
  center - (44 + 48 * (h : ℤ)) ≤ value ∧ value ≤ center

/-- The scale increases by at least 128 per level, allowing missing levels. -/
def Spaced (E : Finset ℕ) (scale : ℕ → ℤ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i ≤ j → 128 * ((j : ℤ) - i) ≤ scale j - scale i

theorem spaced_linear (E : Finset ℕ) : Spaced E (fun i => 128 * (i : ℤ)) := by
  intro i _ j _ _
  dsimp
  omega

/-- All epochs charging a given slot lie within h of the earliest one. -/
theorem window_card {E A : Finset ℕ} {scale : ℕ → ℤ} {h : ℕ} {value : ℤ}
    (gap : Spaced E scale) (sub : A ⊆ E)
    (hits : ∀ i ∈ A, InWindow h (scale i) value) :
    A.card ≤ h + 1 := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  let i := A.min' hA
  have hi : i ∈ A := A.min'_mem hA
  have upper := (hits i hi).2
  have cover : A ⊆ Icc i (i + h) := by
    intro j hj
    have hij : i ≤ j := A.min'_le j hj
    have sep := gap i (sub hi) j (sub hj) hij
    have lower := (hits j hj).1
    exact mem_Icc.mpr ⟨hij, by omega⟩
  apply (card_le_card cover).trans
  rw [Nat.card_Icc]
  omega

/-- A true trace after excluding exceptional tests. Tests must lie in the
frequency window. They need not occur at every eligible slot. -/
structure Trace (σ : Type*) (E : Finset ℕ) (h : ℕ) where
  slots : Finset σ
  changes : ℕ → Finset σ
  tests : ℕ → Finset σ
  changes_sub : ∀ i ∈ E, changes i ⊆ slots
  tests_sub : ∀ i ∈ E, tests i ⊆ slots
  disjoint : (E : Set ℕ).PairwiseDisjoint changes
  scale : ℕ → ℤ
  spaced : Spaced E scale
  bucket : σ → ℤ
  window : ∀ i ∈ E, ∀ s ∈ tests i, InWindow h (scale i) (bucket s)

variable {σ : Type*} {E : Finset ℕ} {h : ℕ}

/-- Each epoch over budget contributes at least cap + 1 units. -/
theorem over_cap (E : Finset ℕ) (cost : ℕ → ℕ) (cap : ℕ) :
    (cap + 1) * (E.filter (fun i => cap < cost i)).card ≤ ∑ i ∈ E, cost i := by
  let A := E.filter (fun i => cap < cost i)
  calc
    _ = ∑ _i ∈ A, (cap + 1) := by simp [A, Nat.mul_comm]
    _ ≤ ∑ i ∈ A, cost i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ E, cost i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

namespace Trace

variable (z : Trace σ E h)

/-- Epochs on which at least one of the two caps is exceeded. -/
def bad (M : ℕ) : Finset ℕ :=
  E.filter (fun i => h < (z.changes i).card ∨ M < (z.tests i).card)

/-- Distinct changes are charged to at most one epoch each. -/
theorem sum_changes : (∑ i ∈ E, (z.changes i).card) ≤ z.slots.card := by
  classical
  rw [← card_biUnion z.disjoint]
  apply card_le_card
  intro s hs
  obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
  exact z.changes_sub i hi hsi

/-- Each slot contributes at most h + 1 test occurrences across epochs. -/
theorem tests_per_slot [DecidableEq σ] (s : σ) :
    (E.filter (fun i => s ∈ z.tests i)).card ≤ h + 1 :=
  window_card (value := z.bucket s) z.spaced (filter_subset _ _) fun i hi =>
    z.window i (mem_filter.mp hi).1 s (mem_filter.mp hi).2

/-- Double-count the pairs of an epoch and a tested slot. -/
theorem sum_tests : (∑ i ∈ E, (z.tests i).card) ≤ (h + 1) * z.slots.card := by
  classical
  calc
    _ = ∑ i ∈ E, ∑ s ∈ z.slots, if s ∈ z.tests i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (z.tests_sub i hi)]
    _ = ∑ s ∈ z.slots, ∑ i ∈ E, if s ∈ z.tests i then 1 else 0 := sum_comm
    _ ≤ ∑ _s ∈ z.slots, (h + 1) := by
      refine sum_le_sum fun s _ => ?_
      rw [← card_filter]
      exact z.tests_per_slot s
    _ = _ := by simp [Nat.mul_comm]

theorem over_changes :
    (h + 1) * (E.filter (fun i => h < (z.changes i).card)).card ≤ z.slots.card :=
  (over_cap E (fun i => (z.changes i).card) h).trans z.sum_changes

theorem over_tests (M : ℕ) :
    (M + 1) * (E.filter (fun i => M < (z.tests i).card)).card ≤
      (h + 1) * z.slots.card :=
  (over_cap E (fun i => (z.tests i).card) M).trans z.sum_tests

theorem bad_union (M : ℕ) :
    (z.bad M).card ≤ (E.filter (fun i => h < (z.changes i).card)).card +
      (E.filter (fun i => M < (z.tests i).card)).card := by
  rw [bad, filter_or]
  exact card_union_le _ _

/-- Markov bound with the exact integer thresholds, for a single trace. -/
theorem bad_fraction (M : ℕ) (hne : E.Nonempty) :
    ((z.bad M).card : ℝ) / E.card ≤
      (z.slots.card : ℝ) / ((h + 1 : ℝ) * E.card) +
      ((h + 1 : ℝ) * z.slots.card) / ((M + 1 : ℝ) * E.card) := by
  have pos : (0 : ℝ) < E.card := by exact_mod_cast card_pos.mpr hne
  rw [div_mul_eq_div_div, div_mul_eq_div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ pos.le
  have union := Nat.cast_le (α := ℝ) |>.mpr (z.bad_union M)
  rw [Nat.cast_add] at union
  refine union.trans (add_le_add ?_ ?_)
  · apply (le_div_iff₀ (show (0 : ℝ) < h + 1 by
      exact_mod_cast Nat.succ_pos h)).mpr
    rw [mul_comm]
    exact_mod_cast z.over_changes
  · apply (le_div_iff₀ (show (0 : ℝ) < M + 1 by
      exact_mod_cast Nat.succ_pos M)).mpr
    rw [mul_comm]
    exact_mod_cast z.over_tests M

/-- Integer form for the square test cap. This holds even when h = 0. -/
theorem bad_square : (h + 1) * (z.bad (h ^ 2)).card ≤ 3 * z.slots.card := by
  have sq : (h + 1) * (h + 1) ≤ 2 * (h ^ 2 + 1) := by
    rcases h with _ | h
    · decide
    · nlinarith
  have test : (h + 1) * (E.filter (fun i => h ^ 2 < (z.tests i).card)).card ≤
      2 * z.slots.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ sq).trans
    rw [mul_assoc, mul_left_comm (h + 1) 2]
    exact Nat.mul_le_mul_left 2 (z.over_tests (h ^ 2))
  apply (Nat.mul_le_mul_left _ (z.bad_union (h ^ 2))).trans
  rw [mul_add]
  exact (Nat.add_le_add z.over_changes test).trans (by omega)

end Trace
end RangeParity.Traffic
