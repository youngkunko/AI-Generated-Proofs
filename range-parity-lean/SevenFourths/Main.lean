import RangeParity.Run
import RangeParity.Experiment
import SevenFourths.Scale

/-!
# A conditional seven-fourths lower bound

This is the seven-fourths analogue of `RangeParity/FiveThirds.lean`. The
epoch simulation is an explicit hypothesis, `Simulates`. Compared with the
five-thirds statement only the budgets change.

* A path may use `h = v³` required words (changes) per epoch, against
  `v²` in the five-thirds statement.
* Optional tests are counted in a frequency window of width `a = v²`, the
  gap budget `⌈h/s⌉` with `s = v` rates. So a slot is tested at no more than
  `v² + 1` epochs, and a path may make at most `4 v⁵` list visits per epoch,
  against `v⁴`.
* The decoder degree is `C v⁴ = (C v) v³`, so the five-thirds presentation
  with coefficient `C v` supplies the game bound.

The theorem then yields the real power `7/4`. Constructing the simulation
from an arbitrary machine (forecasts, marks, `s` rates and certificates) is
not part of this file; the separate modules of this library check the
finite lemmas that construction uses.
-/

noncomputable section
namespace RangeParity

namespace Traffic.Trace
open Finset
variable {σ : Type*} {E : Finset ℕ} {a : ℕ} (z : Trace σ E a)

/-- Epochs over either cap: more than `H` changes or more than `M` tests. -/
def badCaps (H M : ℕ) : Finset ℕ :=
  E.filter (fun i => H < (z.changes i).card ∨ M < (z.tests i).card)

/-- The window of width `a` charges every test to at most `a+1` epochs, so a
test cap of `(a+1)(H+1)` costs the same as the change cap. -/
theorem badCaps_charge (H : ℕ) {M : ℕ} (hM : (a+1)*(H+1) ≤ M+1) :
    (H+1) * (z.badCaps H M).card ≤ 2 * z.slots.card := by
  have hu : (z.badCaps H M).card ≤ (E.filter (fun i => H < (z.changes i).card)).card +
      (E.filter (fun i => M < (z.tests i).card)).card := by
    rw [badCaps, filter_or]
    exact card_union_le _ _
  have hc : (H+1) * (E.filter (fun i => H < (z.changes i).card)).card ≤ z.slots.card :=
    (over_cap E (fun i => (z.changes i).card) H).trans z.sum_changes
  have ht : (H+1) * (E.filter (fun i => M < (z.tests i).card)).card ≤ z.slots.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    calc (a+1) * ((H+1) * (E.filter (fun i => M < (z.tests i).card)).card)
        = ((a+1)*(H+1)) * (E.filter (fun i => M < (z.tests i).card)).card := by ring
      _ ≤ (M+1) * (E.filter (fun i => M < (z.tests i).card)).card := Nat.mul_le_mul_right _ hM
      _ ≤ (a+1) * z.slots.card := z.over_tests M
  calc (H+1) * (z.badCaps H M).card
      ≤ (H+1) * ((E.filter (fun i => H < (z.changes i).card)).card +
          (E.filter (fun i => M < (z.tests i).card)).card) := Nat.mul_le_mul_left _ hu
    _ = (H+1) * (E.filter (fun i => H < (z.changes i).card)).card +
          (H+1) * (E.filter (fun i => M < (z.tests i).card)).card := by ring
    _ ≤ _ := by omega

end Traffic.Trace

namespace SevenFourths

theorem cap (v : ℕ) : (v^2+1)*(v^3+1) ≤ 4*v^5 + 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · exact (visit_cap v hv).trans (Nat.le_succ _)

end SevenFourths

namespace Run
open Finset
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

/-- Trials with `v³` changes, a window of width `v²` and `4 v⁵` tests. -/
def trials74 (v : ℕ) : Trials Ω E (v^3) where
  μ := z.μ
  probes := z.probes
  correct := z.correct
  accurate := z.accurate
  bad x := (z.trace (v^2) x).badCaps (v^3) (4*v^5)
  inside _ := filter_subset _ _
  charge x := ((z.trace (v^2) x).badCaps_charge (v^3) (SevenFourths.cap v)).trans
    (Nat.mul_le_mul (by norm_num : 2 ≤ 3) (z.length (v^2) x))

/-- The witness is one common epoch for the entire experiment. -/
theorem cheap_epoch74 (K : ℕ) (hK : 0 < K) (hD : K ≤ E.card)
    (fast : 400 * (K:ℝ) * z.cost < (E.card:ℝ) ^ (7/4:ℝ)) :
    ∃ v : ℕ, 0 < v ∧ K*v^4 ≤ E.card ∧
      ∃ i ∈ E, (127:ℝ)/200 < (z.trials74 v).mass i := by
  obtain ⟨v, lo, hi⟩ := SevenFourths.choose_fourth E.card K hK
  have hv : 0 < v := by
    by_contra! he
    have hv0 : v = 0 := by omega
    simp [hv0] at hi
    omega
  have small : 100 * (z.trials74 v).cost < E.card * (((v^3:ℕ):ℝ)+1) := by
    change 100 * z.cost < _
    rw [Nat.cast_pow]
    by_contra! hc
    exact (not_le.mpr fast) (SevenFourths.exponent hK hi hc)
  exact ⟨v, hv, lo, (z.trials74 v).select_epoch (card_pos.mp (hK.trans_le hD)) small⟩

/-- Replay must preserve the mass of correct, short, within-budget queries
up to 1/200, at the seven-fourths budgets. The presentation has decoder
degree `C v⁴`. -/
def Simulates74 (R C : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 4*R*(C+1)*v^4 ≤ E.card → ∀ i ∈ E,
    ∃ k : ℕ, 16 ≤ k ∧ ∃ b : Experiment k,
      (z.trials74 v).mass i ≤ b.rate + 1/200 ∧
      b.Represented E.card R (C*v) v

/-- **Seven fourths.** The cost is an expectation. The conclusion is an
actual real power, including the integer effects of both replay cutoffs. -/
theorem seven_fourths {R C : ℕ} (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card)
    (simulation : z.Simulates74 R C) :
    (E.card:ℝ) ^ (7/4:ℝ) ≤ 400 * ((4*R*(C+1):ℕ):ℝ) * z.cost := by
  by_contra! fast
  obtain ⟨v, hv, hsmall, i, hi, hm⟩ := z.cheap_epoch74 _ (by positivity) hD fast
  obtain ⟨k, hk, b, keep, repr⟩ := simulation v hv hsmall i hi
  have hu := b.rate_lt hk hR hv ((SevenFourths.degree_shift R C v hv).trans hsmall) repr
  linarith only [hu, hm, keep]

/-- Transfer to an external scale L, such as log n / log log n. -/
theorem seven_fourths_scale {R C : ℕ} {a L : ℝ}
    (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card) (simulation : z.Simulates74 R C)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (scale : L ≤ a * E.card) :
    L ^ (7/4:ℝ) ≤ a ^ (7/4:ℝ) * (400 * ((4*R*(C+1):ℕ):ℝ) * z.cost) := by
  refine (Real.rpow_le_rpow hL scale (by norm_num : (0:ℝ) ≤ 7/4)).trans ?_
  rw [Real.mul_rpow ha (by positivity)]
  exact mul_le_mul_of_nonneg_left (z.seven_fourths hR hD simulation) (by positivity)

end Run
end RangeParity
