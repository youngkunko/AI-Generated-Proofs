import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # Averaging a deterministic bound over a probability space

The accuracy threshold leaves a gap of 1/600. Integrating the signed
excess preserves this gap without a finite support assumption on the tape.
-/
namespace RangeParity
open MeasureTheory

theorem integrate_bound {T : Type} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] {L a b c : ℝ} {acc q u : T → ℝ}
    (hL : 0 ≤ L) (ia : Integrable acc μ) (iq : Integrable q μ) (iu : Integrable u μ)
    (ha : ∀ t, acc t ≤ 1) (hc : ∀ t, 0 ≤ a * q t + b * u t + c)
    (hm : (2:ℝ)/3 ≤ ∫ t, acc t ∂μ)
    (det : ∀ t, 133/200 ≤ acc t → L ≤ a * q t + b * u t + c) :
    L ≤ 600 * (a * (∫ t, q t ∂μ) + b * (∫ t, u t ∂μ) + c) := by
  have ic : Integrable (fun _ : T => c) μ := integrable_const c
  have ih : Integrable (fun _ : T => (133:ℝ)/200) μ := integrable_const _
  have iqu := (iq.const_mul a).add'' (iu.const_mul b)
  have h : (∫ t, L * (acc t - 133/200) ∂μ) ≤ ∫ t, a * q t + b * u t + c ∂μ := by
    apply integral_mono ((ia.sub' ih).const_mul L) (iqu.add'' ic)
    intro t
    by_cases ht : 133/200 ≤ acc t
    · exact (mul_le_of_le_one_right hL (by linarith only [ha t])).trans (det t ht)
    · exact (mul_nonpos_of_nonneg_of_nonpos hL (by linarith only [ht])).trans (hc t)
  rw [integral_const_mul, integral_sub ia ih, integral_add iqu ic,
    integral_add (iq.const_mul a) (iu.const_mul b), integral_const_mul, integral_const_mul] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  linarith only [h, mul_le_mul_of_nonneg_left hm hL]

end RangeParity
