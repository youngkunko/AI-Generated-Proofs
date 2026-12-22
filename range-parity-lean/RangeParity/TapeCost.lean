import RangeParity.Interleaved

/-!
# Interleaved work for a fixed tape

The threshold applies to the accuracy averaged over all inputs for this
tape. No per-tape accuracy or work condition is needed to define either
quantity or to bound the score above by one.
-/
noncomputable section
namespace RangeParity.Online.Params.MQ
open Moment WindowCost

variable (p : Params) {A V : ℕ} (M : p.Algorithm A V)

theorem accuracy_le_one : accuracy p M ≤ 1 := by
  rw [← accuracy_eq]
  unfold Params.accuracy
  apply mean_le_const
  intro y
  split <;> norm_num

theorem work_nonneg : 0 ≤ total p M := by
  unfold total mean
  positivity

theorem tape_bound (pair : A*V+1 ≤ 2^p.W) (ha : (133:ℝ)/200 ≤ accuracy p M) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 200 * (K:ℝ) * (13 * (total p M / ((p.N:ℝ)*p.L)) + 15) := by
  rw [← accuracy_eq] at ha
  refine (p.tradeoff (machine p M) (other p) pair ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cost_eq]
  have hn : (0:ℝ) < p.N := by exact_mod_cast p.npos
  have hl : (0:ℝ) < p.L := by exact_mod_cast lp p
  have hw : (1:ℝ) ≤ p.W := by exact_mod_cast le_trans (by decide : 1 ≤ 2) p.wide
  have hlw : (p.L:ℝ) ≤ p.W := by exact_mod_cast p.fits
  have hu := work_nonneg p M
  have hnorm : p.normalized (machine p M) (other p) ≤
      2 * (total p M / ((p.N:ℝ)*p.L)) := by
    rw [normalized, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (div_le_div_of_nonneg_right (total_le p M) (by positivity)).trans
      (div_le_div_of_nonneg_left hu (by positivity) (mul_le_mul_of_nonneg_left hlw hn.le))
  have h0 : 0 ≤ p.normalized (machine p M) (other p) := by
    unfold normalized totalCost mean
    positivity
  have hs := div_le_self (by positivity :
    0 ≤ 3 * (2*p.normalized (machine p M) (other p) + 1)) hw
  linarith only [marked_le p M, hnorm, hs]

end RangeParity.Online.Params.MQ
