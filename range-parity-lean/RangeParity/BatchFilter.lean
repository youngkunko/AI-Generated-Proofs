import RangeParity.Norm
import RangeParity.Scale

/-! One and the same polynomial has the required tree error, degree
and Boolean expansion at the budgets used by the lower bound. -/
noncomputable section
namespace RangeParity
open Polynomial Real

theorem batch_filter {k v : ℕ} (hk : 0 < k) (hv : 0 < v) :
    let N := k * (v^2)^2
    let J := k * v^2
    let d := 165 * (k * v^3)
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ d ∧
      CoeffNorm.Cost N p d (exp (993 * ((k * v^3:ℕ):ℝ))) ∧
      ∀ t : Branches.Tree, t.depth ≤ N → (t.result ≠ none → t.needed ≤ J) →
        t.Bounded → |t.eval J (fun e => p.eval (e:ℝ)) - t.ideal| ≤ exp (-10 * (J:ℝ)) := by
  intro N J d
  have hj : 0 < J := by unfold J; positivity
  have hjn : J ≤ N := Nat.mul_le_mul_left k
    (le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (by positivity : v^2 ≠ 0)) (by decide : 2 ≠ (0:ℕ)))
  have root : √((N:ℝ)*J) = ((k * v^3:ℕ):ℝ) := by
    rw [← Nat.cast_mul, show N*J = (k*v^3)^2 from Scale.budget_product k v, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
  have deg := Damping.total_degree hj hjn
  rw [root] at deg
  have hd : J + ∑ i ∈ Finset.range (Damping.layers N J), Damping.degreeAt N J i ≤ d := by
    unfold d
    exact_mod_cast deg
  have hdeg := Damping.degree_P hj hjn
  rw [root] at hdeg
  refine ⟨Damping.P N J, Damping.P_zero hj, ?_, ?_, fun t => Damping.polynomial_correct t hj⟩
  · unfold d
    exact_mod_cast hdeg
  · exact (CoeffNorm.expansion hj hjn).relax hd (by rw [root])

end RangeParity
