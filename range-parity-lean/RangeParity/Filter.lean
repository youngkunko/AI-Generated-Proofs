import RangeParity.Branches
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted error from scalar dyadic suppression

This module proves the scalar-to-branch estimate with no restriction on N
relative to J. A pointwise majorant is divided by e(e+1), so its sum
telescopes. The numerical decay of the factors is an explicit hypothesis.
-/

noncomputable section
namespace RangeParity.Filter

open Real

/-- The factor enforcing the first J roots, evaluated at a natural number. -/
def roots (J e : ℕ) : ℝ :=
  ∏ i ∈ Finset.range J, (1 - (e : ℝ) / ((i : ℝ) + 1))

theorem roots_zero (J : ℕ) : roots J 0 = 1 := by simp [roots]

theorem roots_vanish {J e : ℕ} (he : 0 < e) (hle : e ≤ J) : roots J e = 0 := by
  cases e with
  | zero => exact (lt_irrefl _ he).elim
  | succ e =>
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show e < J from hle))
    have hp : (e : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_succ, div_self hp, sub_self]

/-- The exact absolute value of the initial factor past its last root. -/
theorem abs_roots {J e : ℕ} (he : J < e) : |roots J e| = (Nat.choose (e-1) J : ℝ) := by
  induction J with
  | zero => simp [roots]
  | succ j ih =>
    have hje : j + 1 ≤ e := he.le
    have hje' : (j : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hje
    have hp : 0 < (j : ℝ) + 1 := by positivity
    have hfactor : |(1 : ℝ) - (e : ℝ) / ((j : ℝ)+1)| =
        ((e : ℝ) - 1 - j) / ((j : ℝ)+1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by simpa using hje')))]
      field_simp
      ring
    have hc := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq (e-1) j)
    rw [roots, Finset.prod_range_succ, abs_mul, hfactor, ← roots, ih (by omega),
      ← mul_div_assoc, div_eq_iff hp.ne']
    push_cast [Nat.cast_sub (show j ≤ e-1 by omega), Nat.cast_sub (show 1 ≤ e by omega)] at hc
    exact hc.symm

private theorem two_pow_bound (k : ℕ) : (2 : ℝ)^k ≤ exp (k : ℝ) := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h k

/-- A bound for both binomial factors in the j-th dyadic band. -/
theorem choose_at_scale {n J j : ℕ} (hn : n ≤ 2^(j+3) * J) :
    (Nat.choose n J : ℝ) ≤ exp (((j:ℝ)+4)*J) := by
  have hr : (n:ℝ) ≤ (2:ℝ)^(j+3) * J := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^J / J.factorial := Nat.choose_le_pow_div J n
    _ ≤ ((2:ℝ)^(j+3) * J)^J / J.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr J) (by positivity)
    _ = (2:ℝ)^((j+3)*J) * ((J:ℝ)^J / J.factorial) := by
      rw [mul_pow, pow_mul, mul_div_assoc]
    _ ≤ exp (↑((j+3)*J) : ℝ) * exp (J:ℝ) :=
      mul_le_mul (two_pow_bound _) (pow_div_factorial_le_exp _ (by positivity) _)
        (by positivity) (by positivity)
    _ = _ := by rw [← exp_add]; push_cast; ring_nf

theorem exists_band {J e : ℕ} (hJ : 0 < J) (he : J < e) :
    ∃ j : ℕ, 2^j * J < e ∧ e ≤ 2^(j+1) * J := by
  have h : ∃ i : ℕ, e ≤ 2^i * J :=
    ⟨e, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hJ)⟩
  have hs := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by
    intro hz
    rw [hz, pow_zero, one_mul] at hs
    exact (not_le.mpr he) hs
  exact ⟨Nat.find h - 1, lt_of_not_ge (Nat.find_min h (by omega)), by
    rwa [Nat.sub_add_cancel (by omega)]⟩

private theorem number_at_scale {n J j : ℕ} (hJ : 0 < J)
    (hn : n ≤ 2^(j+3)*J) : (n:ℝ) ≤ exp (((j:ℝ)+4)*J) := by
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ (2:ℝ)^(j+3) * J := by exact_mod_cast hn
    _ ≤ exp (↑(j+3) : ℝ) * exp (J:ℝ) :=
      mul_le_mul (two_pow_bound _) (by linarith [add_one_le_exp (J:ℝ)])
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hJ')]

/-- A pointwise estimate which keeps two extra factors for summation. -/
theorem weighted_at_scale {J j e : ℕ} {x : ℝ} (hJ : 0 < J)
    (hlo : 2^j * J < e) (hhi : e ≤ 2^(j+1) * J)
    (hx : |x| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) :
    (Nat.choose (e+J+1) J : ℝ) * |x| * ((e:ℝ) * ((e:ℝ)+1)) ≤
      exp (-10 * (J:ℝ)) := by
  have hje : J < e := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^j)).trans_lt hlo
  have hs : e+J+1 ≤ 2^(j+3)*J := by
    rw [show j+3 = j+1+2 by omega, pow_add, mul_assoc, mul_left_comm]
    norm_num
    omega
  rw [abs_roots hje] at hx
  let b := exp (((j:ℝ)+4)*J)
  have hc : (Nat.choose (e+J+1) J : ℝ) ≤ b := choose_at_scale hs
  have hr : (Nat.choose (e-1) J : ℝ) ≤ b :=
    choose_at_scale (show e-1 ≤ 2^(j+3)*J by omega)
  have he : (e:ℝ) ≤ b := number_at_scale hJ (show e ≤ 2^(j+3)*J by omega)
  have he' : (e:ℝ)+1 ≤ b := by
    simpa using number_at_scale hJ (show e+1 ≤ 2^(j+3)*J by omega)
  have hb : 0 ≤ b := (exp_pos _).le
  calc
    _ ≤ b * (b * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) * (b*b) := by
      apply mul_le_mul _ (mul_le_mul he he' (by positivity) hb) (by positivity)
        (mul_nonneg hb (mul_nonneg hb (exp_pos _).le))
      exact mul_le_mul hc (hx.trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le))
        (abs_nonneg _) hb
    _ ≤ _ := by
      dsimp [b]
      simp only [← exp_add, exp_le_exp]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) J)]

/-- Telescoping summation, avoiding a separate asymptotic geometric bound. -/
private theorem telescope (N : ℕ) (C : ℝ) :
    (∑ i ∈ Finset.range N, (C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1))) =
      C - C / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The scalar hypotheses are the zeros up to J and the suppression in
each successive dyadic interval. -/
theorem weighted_tail {N J : ℕ} (hJ : 0 < J) (P : ℕ → ℝ)
    (hz : ∀ e, 0 < e → e ≤ J → P e = 0)
    (hs : ∀ e j : ℕ, e ≤ N → 2^j * J < e → e ≤ 2^(j+1) * J →
      |P e| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) :
    ∑ i ∈ Finset.range N, (Nat.choose ((i+1) + J + 1) J : ℝ) * |P (i+1)| ≤
      exp (-10 * (J:ℝ)) := by
  let C := exp (-10 * (J:ℝ))
  have hC : 0 ≤ C := (exp_pos _).le
  calc
    _ ≤ ∑ i ∈ Finset.range N, (C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hden : 0 < ((i:ℝ)+1) * ((i:ℝ)+1+1) := by positivity
      rw [show C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1) =
        C / (((i:ℝ)+1) * ((i:ℝ)+1+1)) by field_simp; ring, le_div_iff₀ hden]
      by_cases h : i+1 ≤ J
      · simpa [hz _ (by omega : 0 < i+1) h] using hC
      obtain ⟨j, hlo, hhi⟩ := exists_band hJ (show J < i+1 by omega)
      have hm := weighted_at_scale hJ hlo hhi (hs _ _ (Finset.mem_range.mp hi) hlo hhi)
      rw [Nat.cast_add, Nat.cast_one] at hm
      exact hm
    _ = C - C / ((N:ℝ)+1) := telescope N C
    _ ≤ _ := sub_le_self _ (div_nonneg hC (by positivity))

/-- R i e denotes the i-th scalar damping factor evaluated at e. -/
def damped (J M : ℕ) (R : ℕ → ℕ → ℝ) (e : ℕ) : ℝ :=
  roots J e * ∏ i ∈ Finset.range M, R i e

theorem damped_zero {J M : ℕ} {R : ℕ → ℕ → ℝ} (h : ∀ i < M, R i 0 = 1) :
    damped J M R 0 = 1 := by
  rw [damped, roots_zero, one_mul]
  exact Finset.prod_eq_one (fun i hi => h i (Finset.mem_range.mp hi))

theorem damped_vanish {J M e : ℕ} (R : ℕ → ℕ → ℝ) (he : 0 < e) (hle : e ≤ J) :
    damped J M R e = 0 := by rw [damped, roots_vanish he hle, zero_mul]

private theorem absorb_two {J : ℕ} (hJ : 0 < J) :
    2 * exp (-40 * (J:ℝ)) ≤ exp (-39 * (J:ℝ)) := by
  have h : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ exp (J:ℝ) * exp (-40 * (J:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (J:ℝ)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- Each activated band contributes a factor at most 2 exp(-40J).
Later factors need only have magnitude at most one. -/
theorem damped_suppression {N J M : ℕ} (hJ : 0 < J) (hM : N ≤ 2^M * J)
    (R : ℕ → ℕ → ℝ)
    (hb : ∀ i < M, ∀ e ≤ N, |R i e| ≤ 1)
    (hd : ∀ i < M, ∀ e ≤ N, 2^i * J ≤ e → |R i e| ≤ 2 * exp (-40 * (J:ℝ)))
    (e j : ℕ) (he : e ≤ N) (hlo : 2^j * J < e) :
    |damped J M R e| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1)) := by
  have hj : j+1 ≤ M := by
    by_contra! hh
    have hpow : (2:ℕ)^M * J ≤ 2^j * J :=
      Nat.mul_le_mul_right J (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  rw [damped, abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hsplit := Finset.prod_range_add (fun i => |R i e|) (j+1) (M-(j+1))
  rw [Nat.add_sub_of_le hj] at hsplit
  rw [hsplit]
  refine le_trans (mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ?_) ?_
  · apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i hi
    have := Finset.mem_range.mp hi
    exact hb _ (by omega) e he
  calc
    _ ≤ ∏ _i ∈ Finset.range (j+1), exp (-39 * (J:ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro i hi
      have := Finset.mem_range.mp hi
      have hu : 2^i * J ≤ e :=
        (Nat.mul_le_mul_right J (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ j))).trans hlo.le
      exact (hd i (by omega) e he hu).trans (absorb_two hJ)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_range, ← exp_nat_mul]
      push_cast
      rw [mul_comm]

/-- Direct connection to the adaptive signed branch estimator.
Only the pointwise scalar factor bounds are assumed here. -/
theorem damped_filter_correct (t : Branches.Tree) {N J M : ℕ}
    (hJ : 0 < J) (hM : N ≤ 2^M * J)
    (R : ℕ → ℕ → ℝ)
    (h0 : ∀ i < M, R i 0 = 1)
    (hb : ∀ i < M, ∀ e ≤ N, |R i e| ≤ 1)
    (hd : ∀ i < M, ∀ e ≤ N, 2^i * J ≤ e → |R i e| ≤ 2 * exp (-40 * (J:ℝ)))
    (hN : t.depth ≤ N) (hcap : t.result ≠ none → t.needed ≤ J) (ht : t.Bounded) :
    |t.eval J (damped J M R) - t.ideal| ≤ exp (-10 * (J:ℝ)) := by
  apply Branches.filter_correct t N J _ _ hN hcap ht (damped_zero h0)
  apply weighted_tail hJ _ (fun _ he hle => damped_vanish R he hle)
  exact fun e j he hlo _ => damped_suppression hJ hM R hb hd e j he hlo

end RangeParity.Filter
