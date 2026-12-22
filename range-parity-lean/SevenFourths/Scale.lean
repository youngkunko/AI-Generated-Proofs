import RangeParity.Scale

/-!
# The fourth-power scale of the seven-fourths budgets

The seven-fourths protocol uses `s = v` sampling rates, `h = v³` required
words per query and a gap budget `a = h / s = v²`. A path then makes at most
`(a+1)(h+1) ≤ 4 v⁵` list visits, and the error-suppressing polynomial has
degree `√(N_e J) = 2 k v⁴` for `N_e = 4 k v⁵` and `J = k v³`. Both the rate
price `s h` and the polynomial price are of order `v⁴`, so `v` is chosen on
the quartic scale `K v⁴ ≈ D`. The last lemma states the exponent `7/4` as a
real power with no asymptotic or rounding hypotheses.
-/

namespace RangeParity
namespace SevenFourths

theorem choose_fourth (D K : ℕ) (hK : 0 < K) :
    ∃ v : ℕ, K * v ^ 4 ≤ D ∧ D < K * (v+1) ^ 4 := by
  let s := (Finset.range (D+1)).filter (fun v => K * v ^ 4 ≤ D)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let v := s.max' hs
  have hv : v ∈ s := Finset.max'_mem _ _
  refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
  by_contra! hn
  have hv' : v + 1 ≤ (v + 1)^4 := by
    nlinarith [Nat.zero_le (v ^ 3), Nat.zero_le (v^2), Nat.zero_le (v^4)]
  have hvD : v + 1 ≤ D :=
    hv'.trans (le_trans (Nat.le_mul_of_pos_left _ hK) hn)
  have hmem : v + 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  have : v + 1 ≤ v := Finset.le_max' _ _ hmem
  omega

/-- The list-visit cap `4 v⁵` dominates the product of the two caps. -/
theorem visit_cap (v : ℕ) (hv : 0 < v) : (v^2+1) * (v^3+1) ≤ 4 * v^5 := by
  have h1 : v^2 + 1 ≤ 2 * v^2 := by nlinarith [Nat.one_le_pow 2 v hv]
  have h2 : v^3 + 1 ≤ 2 * v^3 := by nlinarith [Nat.one_le_pow 3 v hv]
  calc (v^2+1) * (v^3+1) ≤ (2*v^2) * (2*v^3) := Nat.mul_le_mul h1 h2
    _ = 4 * v^5 := by ring

/-- The polynomial budget `N_e J` is the square of the quartic scale. -/
theorem budget_product (k v : ℕ) :
    (k * (4 * v^5)) * (k * v^3) = (2 * (k * v^4))^2 := by ring

/-- The two prices of the protocol at `s = v`, `h = v³`: the final rate
`z₁ = 100(s+1)` on each of the `h` words, and `C` per unit of degree. -/
theorem price (C v : ℕ) (hv : 0 < v) :
    100 * (v+1) * v^3 + C * (2 * v^4) ≤ (200 + 2 * C) * v^4 := by
  have : (v+1) * v^3 ≤ 2 * v^4 := by nlinarith [Nat.one_le_pow 3 v hv]
  nlinarith

/-- With `h = v³` the decoder degree `C v⁴ = (C v) v³` matches the cubic
budget of the five-thirds presentation, at the coefficient `C v`. -/
theorem degree_shift (R C v : ℕ) (hv : 0 < v) :
    4*R*(C*v+1)*v^3 ≤ 4*R*(C+1)*v^4 := by
  have : (C*v+1)*v^3 ≤ (C+1)*v^4 := by nlinarith [Nat.one_le_pow 3 v hv]
  calc 4*R*(C*v+1)*v^3 = 4*R*((C*v+1)*v^3) := by ring
    _ ≤ 4*R*((C+1)*v^4) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem cube_bound (v : ℝ) (hv : 0 ≤ v) : (v+1)^3 ≤ 4 * (v^3+1) := by
  nlinarith [sq_nonneg (v-1), mul_nonneg hv (sq_nonneg (v-1))]

/-- No division by a vanishing scale. If the expected charge is
`D (h+1)` with `h = v³`, the cost is at least a constant times `D^{7/4}`. -/
theorem exponent {D K v : ℕ} {t : ℝ} (hK : 0 < K)
    (hi : D < K * (v+1) ^ 4)
    (charge : (D:ℝ) * ((v:ℝ)^3 + 1) ≤ 100 * t) :
    (D:ℝ) ^ (7/4 : ℝ) ≤ 400 * K * t := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hc : (D:ℝ) ≤ K * ((v:ℝ)+1)^4 := by exact_mod_cast hi.le
  have hv := cube_bound (v:ℝ) (by positivity)
  have hs : (D:ℝ)^3 ≤ (4 * K * ((v:ℝ)^3+1))^4 := by
    calc
      (D:ℝ)^3 ≤ ((K:ℝ) * ((v:ℝ)+1)^4)^3 := pow_le_pow_left₀ (by positivity) hc _
      _ = (K:ℝ)^3 * (((v:ℝ)+1)^3)^4 := by ring
      _ ≤ (K:ℝ)^4 * (4 * ((v:ℝ)^3 + 1))^4 :=
        mul_le_mul (pow_le_pow_right₀ hk (by norm_num)) (pow_le_pow_left₀
          (by positivity) hv _) (by positivity) (by positivity)
      _ = _ := by ring
  have hr : (D:ℝ) ^ (3/4 : ℝ) ≤ 4 * K * ((v:ℝ)^3+1) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D)]
    norm_num
    exact hs
  calc
    (D:ℝ) ^ (7/4 : ℝ) = D * (D:ℝ) ^ (3/4 : ℝ) := by
      rw [show (7/4:ℝ) = 1+3/4 by norm_num, Real.rpow_add_of_nonneg
        (by positivity : (0:ℝ) ≤ D) (by norm_num) (by norm_num), Real.rpow_one]
    _ ≤ D * (4 * K * ((v:ℝ)^3+1)) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 4 * K * ((D:ℝ) * ((v:ℝ)^3+1)) := by ring
    _ ≤ 4 * K * (100*t) := mul_le_mul_of_nonneg_left charge (by positivity)
    _ = _ := by ring

end SevenFourths
end RangeParity
