import RangeParity.Accounting
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

/-!
# Forecasted branching and missed forecasts

**Mass bound.** Bob's branching simulation multiplies the weight of a
branch at each slot. Conditional on everything before the slot, the
multiplier has mean at most `1 + τ`. We model the slots by a finite chain of
kernels on an arbitrary finite state type: the state may contain the
history, the trial records, the tape bits so far and the branch. The
incoming mass after `T` slots is then at most `(1+τ)^T ≤ 2`.

**Forecast excess.** At a branching request the multiplier exceeds one by
at most `1[π < τ] 1[u ∈ C₊] + τ 1[π ≥ τ]`, where `π` is the posterior
probability of `u ∈ C₊`. Its conditional mean is at most `τ`.

**Missed forecasts.** A token whose forecast is high on a fresh tape with
probability `r` stays unmarked after `N` independent trials with probability
at most `(1-r)^N`, and its forced mass on the high event is at most
`2 f √r`. The product is controlled by `r (1-r)^{2N} ≤ 1/(2N)`.
-/

noncomputable section
namespace RangeParity.SevenFourths
open Finset

variable {σ : Type*} [Fintype σ]

theorem avg_mono (μ : Law σ) {f g : σ → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem avg_mul (μ : Law σ) (a : ℝ) (f : σ → ℝ) : μ.avg (fun x => a * f x) = a * μ.avg f := by
  simp only [Law.avg, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem avg_const (μ : Law σ) (a : ℝ) : μ.avg (fun _ => a) = a := by
  simp only [Law.avg, ← sum_mul, μ.total, one_mul]

theorem avg_nonneg (μ : Law σ) {f : σ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.avg f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)

/-- Slot-by-slot kernels and multipliers of a branching simulation. -/
structure Branching (σ : Type*) [Fintype σ] where
  kernel : ℕ → σ → Law σ
  mult : ℕ → σ → σ → ℝ
  nonneg : ∀ t x y, 0 ≤ mult t x y

namespace Branching
variable (b : Branching σ)

/-- Expected total weight that survives slots `t, t+1, …, t+T-1`. -/
def mass : ℕ → ℕ → σ → ℝ
  | 0, _, _ => 1
  | T+1, t, x => (b.kernel t x).avg fun y => b.mult t x y * mass T (t+1) y

theorem mass_nonneg (T t : ℕ) (x : σ) : 0 ≤ b.mass T t x := by
  induction T generalizing t x with
  | zero => simp [mass]
  | succ T ih => exact avg_nonneg _ fun y => mul_nonneg (b.nonneg _ _ _) (ih _ _)

/-- **Mass bound**, each slot costs a factor `1 + τ`. -/
theorem mass_le {τ : ℝ} (hτ : 0 ≤ τ) (step : ∀ t x, (b.kernel t x).avg (b.mult t x) ≤ 1 + τ)
    (T t : ℕ) (x : σ) : b.mass T t x ≤ (1 + τ) ^ T := by
  induction T generalizing t x with
  | zero => simp [mass]
  | succ T ih =>
    simp only [mass]
    calc (b.kernel t x).avg (fun y => b.mult t x y * b.mass T (t+1) y)
        ≤ (b.kernel t x).avg (fun y => (1+τ)^T * b.mult t x y) :=
          avg_mono _ fun y => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ih _ _) (b.nonneg _ _ _)
      _ = (1+τ)^T * (b.kernel t x).avg (b.mult t x) := avg_mul _ _ _
      _ ≤ (1+τ)^T * (1+τ) := mul_le_mul_of_nonneg_left (step t x) (by positivity)
      _ = _ := by ring

/-- The incoming masses at all `T` slots sum to at most `T (1+τ)^T`. -/
theorem total_mass_le {τ : ℝ} (hτ : 0 ≤ τ)
    (step : ∀ t x, (b.kernel t x).avg (b.mult t x) ≤ 1 + τ) (T : ℕ) (x : σ) :
    ∑ j ∈ range T, b.mass j 0 x ≤ T * (1 + τ) ^ T := by
  calc ∑ j ∈ range T, b.mass j 0 x ≤ ∑ _j ∈ range T, (1 + τ) ^ T :=
        sum_le_sum fun j hj => (b.mass_le hτ step j 0 x).trans
          (pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le)
    _ = _ := by simp
end Branching

/-- **Forecast excess.** If `π` is the posterior probability of a positive,
and the multiplier exceeds one by at most `1[π < τ] 1[pos] + τ 1[π ≥ τ]`,
then its mean is at most `1 + τ`. -/
theorem forecast_step (μ : Law σ) (pos : σ → Prop) [DecidablePred pos] {τ : ℝ}
    (m : σ → ℝ)
    (hm : ∀ x, m x ≤ 1 + (if μ.avg (fun y => if pos y then 1 else 0) < τ then
      (if pos x then 1 else 0) else τ)) :
    μ.avg m ≤ 1 + τ := by
  set π := μ.avg (fun y => if pos y then 1 else 0)
  refine (avg_mono μ hm).trans ?_
  by_cases hπ : π < τ
  · simp only [hπ, if_true]
    have h1 : μ.avg (fun x => 1 + (if pos x then (1:ℝ) else 0)) = 1 + π := by
      simp only [Law.avg, mul_add, sum_add_distrib, mul_one, μ.total]
      rfl
    rw [h1]
    linarith
  · simp only [hπ, if_false, avg_const]
    exact le_rfl

/-- `(1+τ)^T ≤ 2` when `τ T ≤ 1/2`. -/
theorem growth_le_two {τ : ℝ} (hτ : 0 ≤ τ) {T : ℕ} (h : τ * T ≤ 1/2) : (1 + τ) ^ T ≤ 2 := by
  have h1 : (1 + τ) ^ T ≤ Real.exp (T * τ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp τ]) _
  have h2 : Real.exp (T * τ) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (1/2) < 1 / (1 - 1/2) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  norm_num at h3
  linarith

/-- **Missed forecasts**, the scalar estimate `r (1-r)^N ≤ 1/N`. -/
theorem missed {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {N : ℕ} (hN : 0 < N) :
    r * (1 - r) ^ N ≤ 1 / N := by
  have hb : 1 + N * r ≤ (1 + r) ^ N := one_add_mul_le_pow (by linarith) N
  have hq : (1 - r) ^ N * (1 + r) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have hp : 0 ≤ (1 - r) ^ N := pow_nonneg (by linarith) _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have key : (1 - r) ^ N * (1 + N * r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb hp).trans hq
  rw [le_div_iff₀ hNr]
  nlinarith

/-- The form used per target: `(√r (1-r)^N)² ≤ 1/(2N)`. -/
theorem missed_sqrt {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {N : ℕ} (hN : 0 < N) :
    (Real.sqrt r * (1 - r) ^ N) ^ 2 ≤ 1 / (2 * N) := by
  rw [mul_pow, Real.sq_sqrt h0, ← pow_mul]
  have := missed h0 h1 (N := N * 2) (by omega)
  rw [show N * 2 = 2 * N by ring] at *
  simpa [Nat.cast_mul] using this

/-- Nonempty subsets of a requirement set, weighted by `ε^{|I|}`. -/
theorem subset_sum {ι : Type*} (R : Finset ι) (ε : ℝ) :
    ∑ I ∈ (R.powerset.filter fun I => I.Nonempty), ε ^ I.card = (1 + ε) ^ R.card - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow ε (1:ℝ) R
  simp only [one_pow, mul_one] at h
  have hsplit := Finset.sum_filter_add_sum_filter_not R.powerset
    (fun I => I.Nonempty) (fun I => ε ^ I.card)
  have hempty : (R.powerset.filter fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [hempty, sum_singleton, card_empty, pow_zero] at hsplit
  rw [add_comm ε 1] at h
  linarith

/-- `(1+ε)^n - 1 ≤ 2 n ε` when `n ε ≤ 1/2`. With `n ≤ T = W²` and
`ε = W^{-50}` this is the `2 W^{-48}` of the second-moment lemma. -/
theorem binomial_tail {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (h : n * ε ≤ 1/2) :
    (1 + ε) ^ n - 1 ≤ 2 * n * ε := by
  have h1 : (1 + ε) ^ n ≤ Real.exp (n * ε) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
  rcases (mul_nonneg (Nat.cast_nonneg n) hε).lt_or_eq with hpos | hzero
  · have h2 := Real.exp_bound_div_one_sub_of_interval' hpos (by linarith)
    have h3 : 1 / (1 - n * ε) ≤ 1 + 2 * (n * ε) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · rw [← hzero, Real.exp_zero] at h1
    nlinarith [hzero]

end RangeParity.SevenFourths
