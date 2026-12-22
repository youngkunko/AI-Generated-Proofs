import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Picking an integer replay budget

If a path is allowed h = v² positive tests and h² total tests per epoch,
the product of the two budgets has square root v³. Choose v on the cubic
scale. The last lemma states the exponent as a real power, with no
asymptotic or rounding hypotheses.
-/

namespace RangeParity
namespace Scale

theorem choose_cube (D K : ℕ) (hK : 0 < K) :
    ∃ v : ℕ, K * v ^ 3 ≤ D ∧ D < K * (v+1) ^ 3 := by
  let s := (Finset.range (D+1)).filter (fun v => K * v ^ 3 ≤ D)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let v := s.max' hs
  have hv : v ∈ s := Finset.max'_mem _ _
  refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
  by_contra! hn
  have hv' : v + 1 ≤ (v + 1)^3 := by
    nlinarith [Nat.zero_le (v ^ 3)]
  have hvD : v + 1 ≤ D :=
    hv'.trans (le_trans (Nat.le_mul_of_pos_left _ hK) hn)
  have hmem : v + 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  have : v + 1 ≤ v := Finset.le_max' _ _ hmem
  omega

theorem budget_product (k v : ℕ) :
    (k * (v^2)^2) * (k * v^2) = (k * v^3)^2 := by ring

/-- No division by a vanishing scale. K pays for the constants in the
decoder amplitude and the moment comparison. -/
theorem exponent {D K v : ℕ} {t : ℝ} (hK : 0 < K)
    (hi : D < K * (v+1) ^ 3)
    (charge : (D:ℝ) * ((v:ℝ)^2 + 1) ≤ 100 * t) :
    (D:ℝ) ^ (5/3 : ℝ) ≤ 200 * K * t := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hc : (D:ℝ) ≤ K * ((v:ℝ)+1)^3 := by exact_mod_cast hi.le
  have hv : ((v:ℝ)+1)^2 ≤ 2 * ((v:ℝ)^2+1) := by nlinarith [sq_nonneg ((v:ℝ)-1)]
  have hs : (D:ℝ)^2 ≤ (2 * K * ((v:ℝ)^2+1))^3 := by
    calc
      (D:ℝ)^2 ≤ ((K:ℝ) * ((v:ℝ)+1)^3)^2 := pow_le_pow_left₀ (by positivity) hc _
      _ = (K:ℝ)^2 * (((v:ℝ)+1)^2)^3 := by ring
      _ ≤ (K:ℝ)^3 * (2 * ((v:ℝ)^2 + 1))^3 :=
        mul_le_mul (pow_le_pow_right₀ hk (by norm_num)) (pow_le_pow_left₀
          (by positivity) hv _) (by positivity) (by positivity)
      _ = _ := by ring
  have hr : (D:ℝ) ^ (2/3 : ℝ) ≤ 2 * K * ((v:ℝ)^2+1) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D)]
    norm_num
    exact hs
  calc
    (D:ℝ) ^ (5/3 : ℝ) = D * (D:ℝ) ^ (2/3 : ℝ) := by
      rw [show (5/3:ℝ) = 1+2/3 by norm_num, Real.rpow_add_of_nonneg
        (by positivity : (0:ℝ) ≤ D) (by norm_num) (by norm_num), Real.rpow_one]
    _ ≤ D * (2 * K * ((v:ℝ)^2+1)) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 2 * K * ((D:ℝ) * ((v:ℝ)^2+1)) := by ring
    _ ≤ 2 * K * (100*t) := mul_le_mul_of_nonneg_left charge (by positivity)
    _ = _ := by ring

end Scale
end RangeParity
