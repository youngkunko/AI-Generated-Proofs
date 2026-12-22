import RangeParity.Filter
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Explicit real damping factors

The paired recurrence gives both a conservation law on the central interval
and an exponential formula to its right. We take twice the leading constant
in the proposed orders to use only the elementary bound 1 + x ≤ exp x.
-/

noncomputable section
namespace RangeParity.Damping
open Real

/-- The first coordinate is the Chebyshev polynomial T_n(x). The second
coordinate is U_{n-1}(x), with U_{-1} = 0. -/
def pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 =>
    let z := pair x n
    (x * z.1 + (x^2 - 1) * z.2, z.1 + x * z.2)

def T (n : ℕ) (x : ℝ) : ℝ := (pair x n).1

theorem recurrence (n : ℕ) (x : ℝ) : T (n+2) x = 2*x*T (n+1) x - T n x := by
  simp only [T, pair]
  ring

theorem invariant (x : ℝ) (n : ℕ) :
    (pair x n).1 ^ 2 + (1-x^2) * (pair x n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pair]
    change (x * (pair x n).1 + (x^2 - 1) * (pair x n).2)^2 +
      (1-x^2)*((pair x n).1 + x * (pair x n).2)^2 = 1
    calc
      _ = (pair x n).1 ^ 2 + (1-x^2) * (pair x n).2 ^ 2 := by ring
      _ = 1 := ih

theorem small_T {x : ℝ} (n : ℕ) (hl : -1 ≤ x) (hu : x ≤ 1) : |T n x| ≤ 1 := by
  have hs : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  apply abs_le_of_sq_le_sq _ zero_le_one
  unfold T
  nlinarith [invariant x n, mul_nonneg hs (sq_nonneg (pair x n).2)]

theorem outside {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ (pair x n).1 ∧ 0 ≤ (pair x n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hs : 0 ≤ x^2 - 1 := by nlinarith
    rw [pair]
    exact ⟨le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hx ih.1)
      (mul_nonneg hs ih.2), add_nonneg (zero_le_one.trans ih.1) (mul_nonneg hx0 ih.2)⟩

theorem pair_mono {x y : ℝ} (n : ℕ) (hx : 1 ≤ x) (h : x ≤ y) :
    (pair x n).1 ≤ (pair y n).1 ∧ (pair x n).2 ≤ (pair y n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have hy : 0 ≤ y := (zero_le_one.trans hx).trans h
    have hs : x^2 - 1 ≤ y^2 - 1 := by nlinarith
    have ht : 0 ≤ y^2 - 1 := by nlinarith
    have hd := outside hx n
    simp only [pair]
    exact ⟨add_le_add (mul_le_mul h ih.1 (zero_le_one.trans hd.1) hy)
      (mul_le_mul hs ih.2 hd.2 ht), add_le_add ih.1 (mul_le_mul h ih.2 hd.2 hy)⟩

private theorem eig {x t : ℝ} (h : t^2 = x^2 - 1) (n : ℕ) :
    (pair x n).1 + t * (pair x n).2 = (x+t)^n := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pow_succ, ← ih, pair]
    simp only [← h]
    ring

theorem explicit_formula {x t : ℝ} (h : t^2 = x^2 - 1) (n : ℕ) :
    2 * T n x = (x+t)^n + (x-t)^n := by
  have hn : (-t)^2 = x^2-1 := by rw [neg_sq, h]
  rw [sub_eq_add_neg, ← eig h, ← eig hn, T]
  ring

theorem lower_T {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    exp ((n:ℝ)*r) ≤ 2 * T n ((1+r^2)/(1-r^2)) := by
  let x := (1+r^2)/(1-r^2)
  let t := 2*r/(1-r^2)
  have hs : 0 < 1-r^2 := by nlinarith
  have ht : t^2 = x^2-1 := by
    dsimp [x,t]
    field_simp
    ring
  have hm : 0 ≤ x-t := by
    dsimp [x,t]
    rw [← sub_div]
    exact div_nonneg (by nlinarith [sq_nonneg (1-r)]) hs.le
  have hx : exp r ≤ x+t := by
    have haux : exp r * (1-r) ≤ 1 := by
      calc
        _ ≤ exp r * exp (-r) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-r)]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ ≤ (1+r)/(1-r) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      _ = _ := by
        dsimp [x,t]
        have hr0 : 0 < 1-r := by linarith
        field_simp
        ring
  rw [explicit_formula ht, exp_nat_mul]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (exp_pos _).le hx n) (pow_nonneg hm n)

/-- Chebyshev order, rounded up at each scale. -/
def order (J : ℕ) (r : ℝ) : ℕ := ⌈40 * (J:ℝ) / r⌉₊

def arg (N u e : ℝ) : ℝ := (N+u-2*e)/(N-u)

def radius (N u : ℝ) : ℝ := √(u/N)

def factor (N u : ℝ) (J : ℕ) (e : ℝ) : ℝ :=
  T (order J (radius N u)) (arg N u e) / T (order J (radius N u)) (arg N u 0)

variable {N u e : ℝ}

theorem radius_range (hu : 0 < u) (hu' : u < N) :
    0 < radius N u ∧ radius N u < 1 := by
  have hn := hu.trans hu'
  have hv := div_pos hu hn
  have hv' : u/N < 1 := (div_lt_one hn).mpr hu'
  exact ⟨sqrt_pos.mpr hv, by unfold radius; nlinarith [sq_sqrt hv.le]⟩

theorem denominator_bound (hu : 0 < u) (hu' : u < N) (J : ℕ) :
    exp (40 * (J:ℝ)) ≤ 2 * T (order J (radius N u)) (arg N u 0) := by
  obtain ⟨hr,hr'⟩ := radius_range hu hu'
  have hn := hu.trans hu'
  have hv := div_pos hu hn
  have hd : 0 < N-u := by linarith
  have hden : arg N u 0 = (1 + radius N u ^ 2)/(1 - radius N u ^ 2) := by
    unfold arg radius
    rw [sq_sqrt hv.le]
    have h : 0 < 1-u/N := sub_pos.mpr ((div_lt_one hn).mpr hu')
    field_simp
  rw [hden]
  refine le_trans (exp_le_exp.mpr ?_) (lower_T hr hr' _)
  exact (div_le_iff₀ hr).mp (Nat.le_ceil _)

theorem arg_zero_ge (hu : 0 < u) (hu' : u < N) : 1 ≤ arg N u 0 :=
  (le_div_iff₀ (sub_pos.mpr hu')).mpr (by linarith)

theorem factor_zero (hu : 0 < u) (hu' : u < N) (J : ℕ) : factor N u J 0 = 1 :=
  div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (outside (arg_zero_ge hu hu') _).1))

theorem factor_bound (hu : 0 < u) (hu' : u < N) (J : ℕ)
    (he : 0 ≤ e) (he' : e ≤ N) : |factor N u J e| ≤ 1 := by
  let n := order J (radius N u)
  have hd : 0 < N-u := by linarith
  have hlo : -1 ≤ arg N u e := (le_div_iff₀ hd).mpr (by linarith)
  have hhi : arg N u e ≤ arg N u 0 :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hc : 1 ≤ T n (arg N u 0) := (outside (arg_zero_ge hu hu') n).1
  have hp : 0 < T n (arg N u 0) := lt_of_lt_of_le zero_lt_one hc
  rw [factor, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  by_cases h : arg N u e ≤ 1
  · exact (small_T n hlo h).trans hc
  · have ha := le_of_not_ge h
    have hb : 1 ≤ T n (arg N u e) := (outside ha n).1
    rw [abs_of_nonneg (zero_le_one.trans hb)]
    exact (pair_mono n ha hhi).1

theorem factor_decay (hu : 0 < u) (hu' : u < N) (J : ℕ)
    (he : u ≤ e) (he' : e ≤ N) : |factor N u J e| ≤ 2 * exp (-40*(J:ℝ)) := by
  let n := order J (radius N u)
  have hd : 0 < N-u := by linarith
  have hlo : -1 ≤ arg N u e := (le_div_iff₀ hd).mpr (by linarith)
  have hhi : arg N u e ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hc : 1 ≤ T n (arg N u 0) := (outside (arg_zero_ge hu hu') n).1
  have hp : 0 < T n (arg N u 0) := lt_of_lt_of_le zero_lt_one hc
  rw [factor, abs_div, abs_of_pos hp, neg_mul, exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ hp (exp_pos _)]
  exact (mul_le_of_le_one_left (exp_pos _).le (small_T n hlo hhi)).trans
    (denominator_bound hu hu' J)

open scoped Classical
def layers (N J : ℕ) : ℕ :=
  if h : ∃ i : ℕ, N ≤ 2^i * J then Nat.find h else 0

theorem layer_properties {n j : ℕ} (hj : 0 < j) :
    n ≤ 2^(layers n j) * j ∧ ∀ i < layers n j, 2^i * j < n := by
  have h : ∃ i : ℕ, n ≤ 2^i * j :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hj)⟩
  rw [layers, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hi => lt_of_not_ge (Nat.find_min h hi)⟩

def scale (j i : ℕ) : ℝ := 2^i * (j:ℝ)
def degreeAt (n j i : ℕ) := order j (radius n (scale j i))
def factors (n j i e : ℕ) := factor n (scale j i) j e

theorem scale_lt {n j i : ℕ} (hj : 0 < j) (hi : i < layers n j) : scale j i < n := by
  unfold scale
  exact_mod_cast (layer_properties hj).2 i hi

theorem scalar_correct (t : Branches.Tree) {n j : ℕ} (hj : 0 < j)
    (hN : t.depth ≤ n) (hcap : t.result ≠ none → t.needed ≤ j) (ht : t.Bounded) :
    |t.eval j (Filter.damped j (layers n j) (factors n j)) - t.ideal| ≤ exp (-10 * (j:ℝ)) := by
  apply Filter.damped_filter_correct t hj (layer_properties hj).1 (factors n j) _ _ _ hN hcap ht
  · intro i hi
    unfold factors
    rw [Nat.cast_zero]
    exact factor_zero (by unfold scale; positivity) (scale_lt hj hi) j
  · intro i hi k hk
    exact factor_bound (by unfold scale; positivity) (scale_lt hj hi) j
      (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)
  · intro i hi k hk he
    exact factor_decay (by unfold scale; positivity) (scale_lt hj hi) j
      (by unfold scale; exact_mod_cast he) (Nat.cast_le.mpr hk)

private theorem scale_product {n j : ℕ} (hn : 0 < n) (i : ℕ) :
    (j:ℝ) ≤ (√((n:ℝ)*j) * (3/4)^i) * radius n (scale j i) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ (9/8:ℝ)^i := one_le_pow₀ (by norm_num)
  unfold radius scale
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  calc
    _ ≤ (j:ℝ)^2 * (9/8:ℝ)^i := le_mul_of_one_le_right (by positivity) hq
    _ = _ := by
      rw [show (9/8:ℝ) = (3/4:ℝ)^2 * 2 by norm_num, mul_pow, ← pow_mul,
        Nat.mul_comm 2 i, pow_mul]
      field_simp
      ring

theorem degreeAt_bound {n j i : ℕ} (hj : 0 < j) (hi : i < layers n j) :
    (degreeAt n j i : ℝ) ≤ 41 * √((n:ℝ)*j) * (3/4)^i := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ((layer_properties hj).2 i hi)
  obtain ⟨hr,hr'⟩ := radius_range (by unfold scale; positivity) (scale_lt hj hi)
  have hjr : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 40*j/radius n (scale j i) by positivity)
  apply le_trans hc.le
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
  linarith [scale_product (j:=j) hn i]

private theorem geom (m : ℕ) : (∑ i ∈ Finset.range m, (3/4:ℝ)^i) ≤ 4 := by
  have h : (∑ i ∈ Finset.range m, (3/4:ℝ)^i) = 4 - 4 * (3/4:ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem total_degree {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ((j + ∑ i ∈ Finset.range (layers n j), degreeAt n j i : ℕ) : ℝ) ≤
      165 * √((n:ℝ)*j) := by
  have hx : (j:ℝ) ≤ √((n:ℝ)*j) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) (by positivity)
  push_cast
  have hs : (∑ i ∈ Finset.range (layers n j), (degreeAt n j i:ℝ)) ≤
      41 * √((n:ℝ)*j) * 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (layers n j), 41 * √((n:ℝ)*j) * (3/4:ℝ)^i :=
        Finset.sum_le_sum (fun i hi => degreeAt_bound hj (Finset.mem_range.mp hi))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom _) (by positivity)
  linarith

open Polynomial

/-- Chebyshev recurrence over the polynomial ring at an affine input. -/
def chebPoly (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => p
  | n+2 => C 2 * p * chebPoly p (n+1) - chebPoly p n

theorem eval_chebPoly (p : ℝ[X]) (x : ℝ) (n : ℕ) :
    (chebPoly p n).eval x = T n (p.eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly, T, pair]
  | one => simp [chebPoly, T, pair]
  | more k hk hk' =>
    rw [chebPoly, eval_sub, eval_mul, eval_mul, eval_C, hk', hk, recurrence]

theorem degree_chebPoly {p : ℝ[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (chebPoly p n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly]
  | one => exact hp
  | more k hk hk' =>
    rw [chebPoly]
    have ha := natDegree_mul_le_of_le (natDegree_C (2:ℝ)).le hp
    refine le_trans (natDegree_sub_le_of_le (natDegree_mul_le_of_le ha hk') hk) ?_
    omega

def affine (n u : ℝ) : ℝ[X] :=
  (C (n+u) - C 2 * X) * C ((n-u)⁻¹)

theorem affine_eval (n u x : ℝ) : (affine n u).eval x = arg n u x := by
  simp [affine, arg, div_eq_mul_inv]

theorem affine_degree (n u : ℝ) : (affine n u).natDegree ≤ 1 := by
  unfold affine
  have hd := natDegree_mul_le_of_le (natDegree_C (2:ℝ)).le (natDegree_X (R := ℝ)).le
  exact natDegree_mul_le_of_le (natDegree_sub_le_of_le (natDegree_C (n+u)).le hd)
    (natDegree_C _).le

def bandPoly (n j i : ℕ) : ℝ[X] :=
  chebPoly (affine n (scale j i)) (degreeAt n j i) *
    C ((T (degreeAt n j i) (arg n (scale j i) 0))⁻¹)

theorem eval_bandPoly (n j i e : ℕ) :
    (bandPoly n j i).eval (e:ℝ) = factors n j i e := by
  rw [bandPoly, eval_mul, eval_C, eval_chebPoly, affine_eval, factors, factor, div_eq_mul_inv]
  rfl

theorem degree_bandPoly (n j i : ℕ) :
    (bandPoly n j i).natDegree ≤ degreeAt n j i := by
  unfold bandPoly
  exact natDegree_mul_le_of_le (degree_chebPoly (affine_degree _ _) _) (natDegree_C _).le

def linearRoot (i : ℕ) : ℝ[X] := 1 - X * C (((i:ℝ)+1)⁻¹)

theorem degree_linearRoot (i : ℕ) : (linearRoot i).natDegree ≤ 1 := by
  unfold linearRoot
  exact natDegree_sub_le_of_le natDegree_one.le
    (natDegree_mul_le_of_le natDegree_X.le (natDegree_C _).le)

/-- The actual one-variable polynomial, before substitution of the sum
of individual missed-test indicators. -/
def P (n j : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.range j, linearRoot i) *
    ∏ i ∈ Finset.range (layers n j), bandPoly n j i

theorem eval_P (n j e : ℕ) :
    (P n j).eval (e:ℝ) = Filter.damped j (layers n j) (factors n j) e := by
  simp only [P, eval_mul, eval_prod, eval_bandPoly, linearRoot, eval_sub, eval_one,
    eval_X, eval_C, Filter.damped, Filter.roots, div_eq_mul_inv]

private theorem degree_prod (q : ℕ → ℝ[X]) (d : ℕ → ℕ)
    (h : ∀ i, (q i).natDegree ≤ d i) (k : ℕ) :
    (∏ i ∈ Finset.range k, q i).natDegree ≤ ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact natDegree_mul_le_of_le ih (h k)

/-- Numerical degree bound for the actual polynomial in ℝ[X]. -/
theorem degree_P {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ((P n j).natDegree : ℝ) ≤ 165 * √((n:ℝ)*j) := by
  apply le_trans _ (total_degree hj hjn)
  apply Nat.cast_le.mpr
  have hr : (∏ i ∈ Finset.range j, linearRoot i).natDegree ≤ j := by
    simpa using degree_prod linearRoot (fun _ => 1) degree_linearRoot j
  exact natDegree_mul_le_of_le hr
    (degree_prod (bandPoly n j) (degreeAt n j) (degree_bandPoly n j) _)

/-- The quantitative branch estimate with no scalar estimates assumed. -/
theorem polynomial_correct (t : Branches.Tree) {n j : ℕ} (hj : 0 < j)
    (hN : t.depth ≤ n) (hcap : t.result ≠ none → t.needed ≤ j) (ht : t.Bounded) :
    |t.eval j (fun e => (P n j).eval (e:ℝ)) - t.ideal| ≤ exp (-10 * (j:ℝ)) := by
  simp only [eval_P]
  exact scalar_correct t hj hN hcap ht

theorem P_zero {n j : ℕ} (hj : 0 < j) : (P n j).eval 0 = 1 := by
  rw [← Nat.cast_zero (R := ℝ), eval_P]
  apply Filter.damped_zero
  intro i hi
  unfold factors
  rw [Nat.cast_zero]
  exact factor_zero (by unfold scale; positivity) (scale_lt hj hi) j

theorem P_tail {n j : ℕ} (hj : 0 < j) :
    ∑ i ∈ Finset.range n, (Nat.choose ((i+1)+j+1) j : ℝ) *
      |(P n j).eval ((i+1 : ℕ):ℝ)| ≤ exp (-10 * (j:ℝ)) := by
  simp only [eval_P]
  apply Filter.weighted_tail hj _ (fun _ he hle => Filter.damped_vanish _ he hle)
  intro e l he hlo _
  apply Filter.damped_suppression hj (layer_properties hj).1
    (factors n j) _ _ e l he hlo
  · intro i hi k hk
    exact factor_bound (by unfold scale; positivity) (scale_lt hj hi) j
      (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)
  · intro i hi k hk ha
    exact factor_decay (by unfold scale; positivity) (scale_lt hj hi) j
      (by unfold scale; exact_mod_cast ha) (Nat.cast_le.mpr hk)

/-- Scalar filter theorem in the form of the three quantitative claims
that precede multilinearization. -/
theorem exists_filter {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧
      (p.natDegree : ℝ) ≤ 165 * √((n:ℝ)*j) ∧
      ∑ i ∈ Finset.range n, (Nat.choose ((i+1)+j+1) j : ℝ) *
        |p.eval ((i+1 : ℕ):ℝ)| ≤ exp (-10 * (j:ℝ)) :=
  ⟨P n j, P_zero hj, degree_P hj hjn, P_tail hj⟩

end RangeParity.Damping
