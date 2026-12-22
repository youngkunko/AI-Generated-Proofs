import RangeParity.Scale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted averaging over histories and epochs

A trial can include the history, all tapes, and the query. It need not be
a product sample. We choose one epoch for the entire distribution.
-/
noncomputable section
namespace RangeParity
open Finset

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

variable {Ω : Type*} [Fintype Ω]

def Law.avg (μ : Law Ω) (f : Ω → ℝ) := ∑ x, μ.w x * f x

structure Trials (Ω : Type*) [Fintype Ω] (E : Finset ℕ) (h : ℕ) where
  μ : Law Ω
  probes : Ω → ℕ
  correct : Ω → Bool
  bad : Ω → Finset ℕ
  inside : ∀ x, bad x ⊆ E
  accurate : (133:ℝ)/200 ≤ μ.avg (fun x => if correct x then 1 else 0)
  charge : ∀ x, (h+1) * (bad x).card ≤ 3 * probes x

namespace Trials

variable {E : Finset ℕ} {h : ℕ} (z : Trials Ω E h)

def cost : ℝ := z.μ.avg fun x => (z.probes x : ℝ)

def keep (i : ℕ) (x : Ω) : ℝ :=
  if z.correct x = true ∧ z.probes x ≤ E.card*(h+1) ∧ i ∉ z.bad x then 1 else 0

def mass (i : ℕ) : ℝ := z.μ.avg (z.keep i)

/-- The two bad-epoch charges and the time cutoff are combined before averaging. -/
theorem pointwise (x : Ω) :
    ((E.card:ℝ) * (if z.correct x then (1:ℝ) else 0) -
      ∑ i ∈ E, z.keep i x) * (h+1:ℝ) ≤ 3 * (z.probes x:ℝ) := by
  have hh : (0:ℝ) ≤ ↑(z.probes x) := by positivity
  by_cases hc : z.correct x = true
  · by_cases ht : z.probes x ≤ E.card*(h+1)
    · have hs : (∑ i ∈ E, z.keep i x) = ((E \ z.bad x).card : ℝ) := by
        rw [show E \ z.bad x = E.filter (fun i => i ∉ z.bad x) by ext; simp,
          Finset.card_filter]
        simp [keep, hc, ht]
      rw [hs, Finset.card_sdiff_of_subset (z.inside x),
        Nat.cast_sub (Finset.card_le_card (z.inside x)), if_pos hc]
      have h0 : ((h:ℝ)+1) * (z.bad x).card ≤ 3 * (z.probes x:ℝ) := by
        exact_mod_cast z.charge x
      linarith
    · have hu : (E.card:ℝ)*((h:ℝ)+1) < (z.probes x:ℝ) := by
        exact_mod_cast (lt_of_not_ge ht)
      simp [keep, hc, ht]
      linarith
  · simp [keep, hc]

theorem total_charge :
    ((E.card:ℝ) * (133/200) - ∑ i ∈ E, z.mass i) * ((h:ℝ)+1) ≤ 3*z.cost := by
  have ha := z.accurate
  have aux : ∑ i ∈ E, z.mass i = ∑ x, z.μ.w x * ∑ i ∈ E, z.keep i x := by
    unfold mass Law.avg
    rw [sum_comm]
    simp_rw [mul_sum]
  have h1 := Finset.sum_le_sum (s := univ)
    (fun x _ => mul_le_mul_of_nonneg_left (z.pointwise x) (z.μ.nonneg x))
  calc
    _ ≤ ((E.card:ℝ) * z.μ.avg (fun x => if z.correct x then 1 else 0) -
          ∑ i ∈ E, z.mass i) * ((h:ℝ)+1) :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by positivity)) _) (by positivity)
    _ = ∑ x, z.μ.w x * (((E.card:ℝ) * (if z.correct x then (1:ℝ) else 0) -
          ∑ i ∈ E, z.keep i x) * (h+1:ℝ)) := by
        rw [aux, Law.avg, mul_sum, ← sum_sub_distrib, sum_mul]
        apply sum_congr rfl
        intro x _
        ring
    _ ≤ _ := h1
    _ = _ := by
        rw [cost, Law.avg, mul_sum]
        apply sum_congr rfl
        intro x _
        ring

theorem select_epoch (hne : E.Nonempty)
    (fast : 100 * z.cost < E.card * ((h:ℝ)+1)) :
    ∃ i ∈ E, (127:ℝ)/200 < z.mass i := by
  by_contra! hall
  have hu := sum_le_sum hall
  rw [sum_const, nsmul_eq_mul] at hu
  have hn : (0:ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr hne
  have h0 := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (h:ℝ)+1 by positivity)
  have h2 : (0:ℝ) < E.card * ((h:ℝ)+1) := by positivity
  linarith [z.total_charge]

end Trials
end RangeParity

