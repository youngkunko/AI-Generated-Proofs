import RangeParity.Accounting
import RangeParity.Traffic

/-! The traffic conditions apply separately to the true trace at each budget. -/
noncomputable section
namespace RangeParity
open Finset

structure Run (Ω σ : Type) [Fintype Ω] (E : Finset ℕ) where
  μ : Law Ω
  probes : Ω → ℕ
  correct : Ω → Bool
  accurate : (133:ℝ)/200 ≤ μ.avg (fun x => if correct x then 1 else 0)
  trace : ∀ h : ℕ, Ω → Traffic.Trace σ E h
  length : ∀ h x, (trace h x).slots.card ≤ probes x

namespace Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

def cost := z.μ.avg fun x => (z.probes x : ℝ)

def trials (h : ℕ) : Trials Ω E h where
  μ := z.μ
  probes := z.probes
  correct := z.correct
  accurate := z.accurate
  bad x := (z.trace h x).bad (h^2)
  inside _ := filter_subset _ _
  charge x := (z.trace h x).bad_square.trans (Nat.mul_le_mul_left _ (z.length h x))

/-- The witness is one common epoch for the entire experiment. -/
theorem cheap_epoch (K : ℕ) (hK : 0 < K) (hD : K ≤ E.card)
    (fast : 200 * (K:ℝ) * z.cost < (E.card:ℝ) ^ (5/3:ℝ)) :
    ∃ v : ℕ, 0 < v ∧ K*v^3 ≤ E.card ∧
      ∃ i ∈ E, (127:ℝ)/200 < (z.trials (v^2)).mass i := by
  obtain ⟨v, lo, hi⟩ := Scale.choose_cube E.card K hK
  have hv : 0 < v := by
    by_contra! he
    have hv0 : v = 0 := by omega
    simp [hv0] at hi
    omega
  have small : 100 * (z.trials (v^2)).cost < E.card * (((v^2:ℕ):ℝ)+1) := by
    change 100 * z.cost < _
    rw [Nat.cast_pow]
    by_contra! hc
    exact (not_le.mpr fast) (Scale.exponent hK hi hc)
  exact ⟨v, hv, lo, (z.trials (v^2)).select_epoch (card_pos.mp (hK.trans_le hD)) small⟩
end Run
end RangeParity
