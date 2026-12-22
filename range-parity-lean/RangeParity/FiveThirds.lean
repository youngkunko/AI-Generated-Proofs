import RangeParity.Run
import RangeParity.Experiment

/-!
# A conditional five-thirds lower bound

The epoch simulation is an explicit hypothesis. This file does not construct
it from an arbitrary cell-probe algorithm. See Simulates and
Experiment.Represented for the exact conditions.
-/
noncomputable section
namespace RangeParity
namespace Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

/-- Replay must preserve the mass of correct, short, within-budget queries
up to 1/200. For every retained selector there must also be a pointwise
approximation by a query-independent advice scheme on uniform hidden bits.
The scheme may use an arbitrary independent finite random tape. -/
def Simulates (R C : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 4*R*(C+1)*v^3 ≤ E.card → ∀ i ∈ E,
    ∃ k : ℕ, 16 ≤ k ∧ ∃ b : Experiment k,
      (z.trials (v^2)).mass i ≤ b.rate + 1/200 ∧
      b.Represented E.card R C v

/-- The cost is an expectation. The conclusion is an actual real power,
including the integer effects of both replay cutoffs. -/
theorem five_thirds {R C : ℕ} (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card)
    (simulation : z.Simulates R C) :
    (E.card:ℝ) ^ (5/3:ℝ) ≤ 200 * ((4*R*(C+1):ℕ):ℝ) * z.cost := by
  by_contra! fast
  obtain ⟨v, hv, hsmall, i, hi, hm⟩ := z.cheap_epoch _ (by positivity) hD fast
  obtain ⟨k, hk, b, keep, repr⟩ := simulation v hv hsmall i hi
  have hu := b.rate_lt hk hR hv hsmall repr
  linarith only [hu, hm, keep]

/-- Transfer to an external scale L, such as log n / log log n.
Constructing the epoch schedule and proving the scale comparison are
separate obligations. -/
theorem five_thirds_scale {R C : ℕ} {a L : ℝ}
    (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card) (simulation : z.Simulates R C)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (scale : L ≤ a * E.card) :
    L ^ (5/3:ℝ) ≤ a ^ (5/3:ℝ) * (200 * ((4*R*(C+1):ℕ):ℝ) * z.cost) := by
  refine (Real.rpow_le_rpow hL scale (by norm_num : (0:ℝ) ≤ 5/3)).trans ?_
  rw [Real.mul_rpow ha (by positivity)]
  exact mul_le_mul_of_nonneg_left (z.five_thirds hR hD simulation) (by positivity)

end Run
end RangeParity
