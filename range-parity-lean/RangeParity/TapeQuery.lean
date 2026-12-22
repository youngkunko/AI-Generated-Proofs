import RangeParity.Dynamic
import RangeParity.TapeCost

/-! # Integrable statistics for a fixed private tape -/
noncomputable section
namespace RangeParity.Online
open WindowCost Moment Params

namespace Params
variable (p : Params) {A V : ℕ}

/-- Success on a randomly stopped insertion prefix and a fresh query. -/
def hit (M : p.Algorithm A V) :=
  p.accuracy (fun _ : Unit => M) (fun _ _ => none)

/-- Expected probes of just that query. -/
def Q (M : p.Algorithm A V) :=
  p.queryCost (fun _ : Unit => M) (fun _ _ => none)

/-- Mean work on the uninterrupted insertion stream. -/
def U (M : p.Algorithm A V) :=
  p.totalCost (fun _ : Unit => M) (fun _ _ => none)

theorem hit_le (M : p.Algorithm A V) : p.hit M ≤ 1 := by
  unfold hit accuracy
  apply mean_le_const
  intro y
  split <;> norm_num

theorem costs_nonneg (M : p.Algorithm A V) : 0 ≤ p.Q M ∧ 0 ≤ p.U M := by
  unfold Q U queryCost totalCost mean
  constructor <;> positivity

theorem query_tape (M : p.Algorithm A V) (pair : A*V+1 ≤ 2^p.W)
    (ha : 133/200 ≤ p.hit M) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 200 * (K:ℝ) * p.Q M +
      (200 * (K:ℝ) * (12 / ((p.N:ℝ) * p.W)) / p.W) * p.U M +
      200 * (K:ℝ) * 3 / p.W := by
  refine (p.tradeoff (fun _ : Unit => M) (fun _ _ => none) pair ha).trans_eq ?_
  unfold Q U normalized
  ring

theorem query_budget {q u tu : ℝ} (ht : 8*tu ≤ p.W)
    (hu : u ≤ 2 * (p.N:ℝ) * 4 * p.L * tu) :
    200 * (K:ℝ) * q + (200 * (K:ℝ) * (12 / ((p.N:ℝ) * p.W)) / p.W) * u +
      200 * (K:ℝ) * 3 / p.W ≤ 200 * (K:ℝ) * (q + 15) := by
  have hw : (1:ℝ) ≤ p.W := by exact_mod_cast le_trans (by decide : 1 ≤ 2) p.wide
  have hw0 : (0:ℝ) < p.W := by linarith
  have hl : (p.L:ℝ) ≤ p.W := by exact_mod_cast (show p.L ≤ p.W from p.fits)
  have hN := p.npos
  have hb : u ≤ (p.N:ℝ) * p.W * p.W := by
    refine hu.trans ?_
    calc
      _ = (p.N:ℝ) * p.L * (8*tu) := by ring
      _ ≤ (p.N:ℝ) * p.L * p.W := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hw0.le
  have h : 2 * u / ((p.N:ℝ) * p.W) ≤ 2 * p.W := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hb]
  have he : 3 * (2 * (2*u/((p.N:ℝ)*p.W)) + 1) / p.W ≤ 15 :=
    (div_le_iff₀ hw0).mpr (by linarith only [h,hw])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left he q) (by positivity : (0:ℝ) ≤ 200*K))
  ring

end Params
end RangeParity.Online
