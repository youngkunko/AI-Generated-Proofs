import RangeParity.BatchFilter
import SevenFourths.Scale

/-!
# The error-suppressing polynomial at the seven-fourths budgets

The five-thirds library builds one polynomial `Damping.P N J` for a tree of
depth `N` with at most `J` needed units, of degree `O(√(N J))`. At the
seven-fourths budgets a batch of `k` queries has at most `N_e = 4 k v⁵`
list visits and `J = k v³` required words, so `√(N_e J) = 2 k v⁴`. This is
the only place where the Chebyshev degree enters, and it is quartic in `v`,
matching the price `s h = v⁴` of the rates.
-/

noncomputable section
namespace RangeParity.SevenFourths
open Polynomial Real

theorem batch_filter {k v : ℕ} (hk : 0 < k) (hv : 0 < v) :
    let N := k * (4 * v^5)
    let J := k * v^3
    let d := 165 * (2 * (k * v^4))
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ d ∧
      CoeffNorm.Cost N p d (exp (993 * ((2 * (k * v^4):ℕ):ℝ))) ∧
      ∀ t : Branches.Tree, t.depth ≤ N → (t.result ≠ none → t.needed ≤ J) →
        t.Bounded → |t.eval J (fun e => p.eval (e:ℝ)) - t.ideal| ≤ exp (-10 * (J:ℝ)) := by
  intro N J d
  have hj : 0 < J := by unfold J; positivity
  have hjn : J ≤ N := by
    unfold J N
    apply Nat.mul_le_mul_left k
    have : v^3 ≤ v^5 := Nat.pow_le_pow_right hv (by norm_num)
    omega
  have root : √((N:ℝ)*J) = ((2 * (k * v^4):ℕ):ℝ) := by
    rw [← Nat.cast_mul, show N*J = (2 * (k*v^4))^2 from budget_product k v, Nat.cast_pow,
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

end RangeParity.SevenFourths
