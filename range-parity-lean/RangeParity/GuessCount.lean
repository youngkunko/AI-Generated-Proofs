import RangeParity.Compile
import RangeParity.Filter

/-!
# Cost of enumerating guessed positive positions

Charge a factor v for each positive budget unit and a factor 1+1/v
for each possible position. At the square and fourth-power budgets the
two factors each cost at most exp(k v³).
-/
noncomputable section
namespace RangeParity.Compile.Program
open Finset Real
variable {I : Type} [DecidableEq I]

theorem guesses_weight (xs : List I) (j : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    ((guesses xs j).card : ℝ) ≤ a^j * (a⁻¹ + 1)^xs.length := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb : 1 ≤ a⁻¹ + 1 := le_add_of_nonneg_left (inv_nonneg.mpr ha'.le)
  induction xs generalizing j with
  | nil => simpa [guesses] using one_le_pow₀ (n := j) ha
  | cons i is ih =>
    cases j with
    | zero =>
      rw [guesses, List.length_cons]
      exact (ih 0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_succ _))
        (by positivity))
    | succ j =>
      rw [guesses, List.length_cons]
      have h := (card_union_le ((guesses is j).image (insert i)) (guesses is (j+1))).trans
        (Nat.add_le_add_right card_image_le _)
      have h' := Nat.cast_le (α := ℝ) |>.mpr h
      rw [Nat.cast_add] at h'
      apply h'.trans
      apply (add_le_add (ih j) (ih (j+1))).trans
      rw [pow_succ a, pow_succ (a⁻¹ + 1)]
      apply le_of_eq
      field_simp

theorem guesses_bound {k v : ℕ} (xs : List I) (_hx : xs.Nodup)
    (hlen : xs.length = k * (v^2)^2) (_hk : 0 < k) (hv : 0 < v) :
    ((guesses xs (k*v^2)).card : ℝ) ≤ Real.exp (3 * ((k*v^3:ℕ):ℝ)) := by
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0:ℝ) < v := by exact_mod_cast hv
  apply (guesses_weight xs (k*v^2) v hv').trans
  rw [hlen]
  have h₁ : (v:ℝ) ≤ exp (v:ℝ) := by linarith [Real.add_one_le_exp (v:ℝ)]
  have h₂ := Real.add_one_le_exp (v:ℝ)⁻¹
  apply (mul_le_mul (pow_le_pow_left₀ hv0.le h₁ (k*v^2))
    (pow_le_pow_left₀ (by positivity) h₂ (k*(v^2)^2)) (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  simp only [Nat.cast_mul, Nat.cast_pow]
  have he : (k:ℝ) * ((v:ℝ)^2)^2 * (v:ℝ)⁻¹ = k * (v:ℝ)^3 := by
    field_simp
  rw [he]
  nlinarith [show 0 ≤ (k:ℝ) * (v:ℝ)^3 by positivity]

end RangeParity.Compile.Program
