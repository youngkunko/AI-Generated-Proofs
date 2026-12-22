import RangeParity.MachineBound
import RangeParity.RoundAccounting

/-!
# Lower bounds averaged over private tapes

The deterministic threshold 133/200 leaves a gap of 1/600 below 2/3.
We apply the deterministic theorem to one weighted sum of the two costs.
Individual tapes need no update guarantee, and the two costs may be correlated.
-/
noncomputable section
namespace RangeParity
open Moment

variable {T : Type} [Fintype T]

/-- A tape contributes at least the signed excess of its accuracy over the
deterministic threshold, multiplied by the target lower bound. -/
theorem Law.randomized_lower (μ : Law T) {L : ℝ} {accuracy cost : T → ℝ}
    (hL : 0 ≤ L) (ha : ∀ t, accuracy t ≤ 1) (hc : ∀ t, 0 ≤ cost t)
    (hm : 2/3 ≤ μ.avg accuracy)
    (det : ∀ t, 0 < μ.w t → 133/200 ≤ accuracy t → L ≤ cost t) :
    L ≤ 600 * μ.avg cost := by
  have hb : μ.avg (fun t => L * (accuracy t - 133/200)) ≤ μ.avg cost := by
    apply μ.avg_mono_support
    intro t ht
    by_cases h : 133/200 ≤ accuracy t
    · exact (mul_le_of_le_one_right hL (by linarith only [ha t])).trans (det t ht h)
    · exact (mul_nonpos_of_nonneg_of_nonpos hL (by linarith only [h])).trans (hc t)
  rw [μ.mul_avg, μ.avg_sub, μ.avg_const] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left hm hL]

namespace Online.Params
open Geometry
variable (p : Params) {A V : ℕ} (μ : Law T)

/-- A uniformly sampled auxiliary parameter can encode the sequence of
earlier queries in addition to the independent, arbitrarily weighted tape. -/
theorem randomized_tradeoff {σ : Type} [Fintype σ] [Nonempty σ]
    (M : T → σ → p.Algorithm A V) (past : T → σ → ℕ → Option Point)
    (pair : A*V+1 ≤ 2^p.W)
    (ha : (2:ℝ)/3 ≤ μ.avg (fun t => p.accuracy (M t) (past t))) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 600 * (200 * (K:ℝ) *
      (μ.avg (fun t => p.queryCost (M t) (past t)) +
        3 * (2 * (2 * μ.avg (fun t => p.totalCost (M t) (past t)) /
          ((p.N:ℝ) * p.W)) + 1) / p.W)) := by
  have bound (t : T) : p.accuracy (M t) (past t) ≤ 1 := by
    unfold accuracy
    apply mean_le_const
    intro y
    split <;> norm_num
  have hr := μ.randomized_lower
    (L := (p.D:ℝ)^(5/3:ℝ))
    (cost := fun t => 200 * (K:ℝ) * (p.queryCost (M t) (past t) +
      3 * (2*p.normalized (M t) (past t) + 1) / p.W))
    (by positivity) bound (by
      intro t
      unfold queryCost normalized totalCost mean
      positivity) ha (fun t _ h => p.tradeoff (M t) (past t) pair h)
  unfold normalized at hr
  rw [μ.mul_avg, μ.avg_add, μ.avg_div, μ.mul_avg, μ.avg_add, μ.avg_const,
    μ.mul_avg, μ.avg_div, μ.mul_avg] at hr
  exact hr

/-- The full stream has 2 N rounds, each with 4 L insertions. The update
budget and the accuracy requirement are both averaged over the same law. -/
theorem randomized_final_query (M : T → p.Algorithm A V)
    (pair : A*V+1 ≤ 2^p.W) {tu : ℝ} (ht : 8*tu ≤ p.W)
    (ha : (2:ℝ)/3 ≤ μ.avg (fun t => p.accuracy (fun _ : Unit => M t) (fun _ _ => none)))
    (hu : μ.avg (fun t => p.totalCost (fun _ : Unit => M t) (fun _ _ => none)) ≤
      2 * (p.N:ℝ) * 4 * p.L * tu) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 600 * (200 * (K:ℝ) *
      (μ.avg (fun t => p.queryCost (fun _ : Unit => M t) (fun _ _ => none)) + 15)) := by
  have hw : (1:ℝ) ≤ p.W := by exact_mod_cast le_trans (by decide : 1 ≤ 2) p.wide
  have hw0 : (0:ℝ) < p.W := by linarith
  have hl : (p.L:ℝ) ≤ p.W := by exact_mod_cast (show p.L ≤ p.W from p.fits)
  have hb : 2 * (p.N:ℝ) * 4 * p.L * tu ≤ p.N * (p.W:ℝ) * p.W := by
    calc
      _ = (p.N:ℝ) * p.L * (8*tu) := by ring
      _ ≤ (p.N:ℝ) * p.L * p.W := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hw0.le
  have h : 2 * μ.avg (fun t => p.totalCost (fun _ : Unit => M t) (fun _ _ => none)) /
      ((p.N:ℝ) * p.W) ≤ 2 * p.W := by
    have := p.npos
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hu.trans hb]
  apply (p.randomized_tradeoff μ (fun t (_ : Unit) => M t) (fun _ _ _ => none) pair ha).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  exact (div_le_iff₀ hw0).mpr (by linarith only [h,hw])

/-- Per-input error and expected amortized update guarantees imply the two
distributional hypotheses above. The mark is never passed to the machine. -/
theorem randomized_final_query_of_pointwise (M : T → p.Algorithm A V)
    (pair : A*V+1 ≤ 2^p.W) {tu : ℝ} (ht : 8*tu ≤ p.W)
    (ha : ∀ (X : p.Table) (b : p.Mark) (j : p.Ask),
      (2:ℝ)/3 ≤ μ.avg (fun t => if (M t).answer (p.stream (fun _ _ => none) ((),X))
        (p.focal b) (p.raw j) = p.truth X b j then 1 else 0))
    (hu : ∀ X : p.Table, μ.avg (fun t =>
        (((M t).start (p.stream (fun _ _ => none) ((),X)) (2*p.N)).cost:ℝ)) ≤
      2 * (p.N:ℝ) * 4 * p.L * tu) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 600 * (200 * (K:ℝ) *
      (μ.avg (fun t => p.queryCost (fun _ : Unit => M t) (fun _ _ => none)) + 15)) := by
  apply p.randomized_final_query μ M pair ht
  · unfold accuracy
    rw [μ.avg_mean]
    refine (mean_const (X := p.Hist Unit × p.Ask) (2/3)).ge.trans (mean_mono ?_)
    rintro ⟨⟨⟨⟨⟩,X⟩,b⟩,j⟩
    simpa only [success, answer, decide_eq_true_eq] using ha X b j
  · unfold totalCost
    rw [μ.avg_mean]
    apply mean_le_const
    rintro ⟨⟨⟩,X⟩
    exact hu X

end Online.Params
end RangeParity
