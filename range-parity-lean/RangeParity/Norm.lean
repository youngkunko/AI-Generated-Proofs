import RangeParity.Damping
open Polynomial Real

noncomputable section
namespace RangeParity.CoeffNorm
open Damping

/-- Explicit expansion in Boolean monomials. Repeated monomials can have
different indices. The norm counts all of them before cancellation. -/
def Cost (n : ℕ) (p : ℝ[X]) (d : ℕ) (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (r : I → Finset (Fin n)),
    (∀ R : Finset (Fin n), p.eval (R.card:ℝ) = ∑ i, if r i ⊆ R then c i else 0) ∧
    (∀ i, (r i).card ≤ d) ∧ ∑ i, |c i| ≤ x

variable {n j d e : ℕ} {p q : ℝ[X]} {x y : ℝ}

theorem Cost.relax (h : Cost n p d x) (hd : d ≤ e) (hx : x ≤ y) : Cost n p e y := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  exact ⟨I,f,c,r,hp,fun i => (hr i).trans hd,hc.trans hx⟩

theorem constCost (a : ℝ) : Cost n (C a) 0 |a| := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => ∅,?_,?_,?_⟩ <;> simp

theorem oneCost : Cost n 1 0 1 := by simpa using constCost (n:=n) 1

theorem varCost : Cost n X 1 n := by
  refine ⟨Fin n,inferInstance,fun _ => 1,fun i => {i},?_,by simp,by simp⟩
  intro R
  simp only [eval_X,Finset.singleton_subset_iff]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

theorem Cost.sub (h : Cost n p d x) (k : Cost n q e y) :
    Cost n (p-q) (max d e) (x+y) := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  obtain ⟨J,g,b,s,hq,hs,hb⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (fun i => -b i),Sum.elim r s,?_,?_,?_⟩
  · intro R
    rw [eval_sub,hp,hq,Fintype.sum_sum_type,sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp only [Sum.elim_inl, Sum.elim_inr]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  · rintro (i|i)
    · exact (hr i).trans (le_max_left _ _)
    · exact (hs i).trans (le_max_right _ _)
  · rw [Fintype.sum_sum_type]
    simpa using add_le_add hc hb

theorem Cost.mul (h : Cost n p d x) (k : Cost n q e y) :
    Cost n (p*q) (d+e) (x*y) := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  obtain ⟨J,g,b,s,hq,hs,hb⟩ := k
  refine ⟨I × J,inferInstance,fun z => c z.1 * b z.2,fun z => r z.1 ∪ s z.2,?_,?_,?_⟩
  · intro R
    rw [eval_mul,hp,hq,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hi : r i ⊆ R <;> by_cases ha : s a ⊆ R <;>
      simp [Finset.union_subset_iff,hi,ha]
  · exact fun z => (Finset.card_union_le _ _).trans (Nat.add_le_add (hr z.1) (hs z.2))
  · rw [Fintype.sum_prod_type]
    simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hc hb (by positivity) (le_trans (by positivity) hc)

theorem power_le_T (hx : 1 ≤ x) (k : ℕ) : x^k ≤ T k x := by
  induction k with
  | zero => simp [T,pair]
  | succ k ih =>
    rw [pow_succ', T,pair]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hx))
      (mul_nonneg (by nlinarith) (outside hx k).2)

theorem chebCost (hx : 1 ≤ x) (h : Cost n p 1 (3*x)) (k : ℕ) :
    Cost n (chebPoly p k) k ((7*x)^k) := by
  have hx0 := zero_le_one.trans hx
  induction k using Nat.twoStepInduction with
  | zero => simpa [chebPoly] using (oneCost (n:=n))
  | one =>
    rw [chebPoly,pow_one]
    exact h.relax le_rfl (by linarith)
  | more k hk hk' =>
    rw [chebPoly]
    apply ((((constCost 2).mul h).mul hk').sub hk).relax (by omega)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2), pow_succ _ (k+1),pow_succ _ k]
    have hs : 1 ≤ 7*x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (7*x)^k by positivity)]

theorem affineCost {u : ℝ} (hu : 0 < u) (hu' : u < n) :
    Cost n (affine n u) 1 (3 * arg n u 0) := by
  have hnu := sub_pos.mpr hu'
  apply (((constCost ((n:ℝ)+u)).sub ((constCost 2).mul varCost)).mul
    (constCost (((n:ℝ)-u)⁻¹))).relax (by decide)
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+u),abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (inv_pos.mpr hnu),arg, ← div_eq_mul_inv, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hnu.le

theorem bandCost {i : ℕ} (hj : 0 < j) (hi : i < layers n j) :
    Cost n (bandPoly n j i) (degreeAt n j i) (7 ^ degreeAt n j i) := by
  have hu : 0 < scale j i := by unfold scale; positivity
  have hx := arg_zero_ge hu (scale_lt hj hi)
  have hp : 0 < T (degreeAt n j i) (arg n (scale j i) 0) :=
    lt_of_lt_of_le zero_lt_one (outside hx _).1
  apply ((chebCost hx (affineCost hu (scale_lt hj hi)) (degreeAt n j i)).mul
    (constCost ((T (degreeAt n j i) (arg n (scale j i) 0))⁻¹))).relax le_rfl
  rw [abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp, mul_pow]
  exact mul_le_mul_of_nonneg_left (power_le_T hx _) (by positivity)

theorem bandsCost (hj : 0 < j) (k : ℕ) (hk : k ≤ layers n j) :
    Cost n (∏ i ∈ Finset.range k, bandPoly n j i)
      (∑ i ∈ Finset.range k, degreeAt n j i) (7 ^ ∑ i ∈ Finset.range k, degreeAt n j i) := by
  induction k with
  | zero => simpa using (oneCost (n:=n))
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,pow_add]
    exact (ih (by omega)).mul (bandCost hj hk)

theorem rootsCost (k : ℕ) (hk : k ≤ j) :
    Cost n (∏ i ∈ Finset.range k, linearRoot i) k
      (((n:ℝ)+j)^k / k.factorial) := by
  induction k with
  | zero => simpa using (oneCost (n:=n))
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have ht := oneCost.sub (varCost (n:=n) |>.mul (constCost (((k:ℝ)+1)⁻¹)))
    apply ((ih (by omega)).mul ht).relax le_rfl
    have hkk : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [abs_of_pos (by positivity : 0 < ((k:ℝ)+1)⁻¹),Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    rw [mul_comm (k.factorial:ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hkk (show 0 ≤ ((n:ℝ)+j)^k by positivity)]

theorem rootsBound (hj : 0 < j) (hjn : j ≤ n) :
    ((n:ℝ)+j)^j / j.factorial ≤ exp (3*√((n:ℝ)*j)) := by
  let r := √((n:ℝ)*j) / j
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : 0 ≤ r := by unfold r; positivity
  have hr2 : (j:ℝ)*r^2 = n := by
    unfold r
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have hsum : (n:ℝ)+j ≤ j * exp (2*r) := by
    rw [two_mul,exp_add,← sq]
    have ha : r^2+1 ≤ exp r ^ 2 := by nlinarith [add_one_le_exp r]
    nlinarith [mul_le_mul_of_nonneg_left ha hj'.le]
  have hjr : (j:ℝ) ≤ √((n:ℝ)*j) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) hj'.le
  calc
    _ ≤ ((j:ℝ) * exp (2*r))^j / j.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum _) (by positivity)
    _ = ((j:ℝ)^j / j.factorial) * exp ((j:ℝ)*(2*r)) := by
      rw [exp_nat_mul,mul_pow,div_mul_eq_mul_div]
    _ ≤ exp j * exp ((j:ℝ)*(2*r)) :=
      mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ hj'.le j) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      have he : (j:ℝ)*r = √((n:ℝ)*j) := by unfold r; field_simp
      linarith

/-- After substituting the sum of the Boolean variables, the polynomial
admits a signed monomial expansion with degree and log norm both O(√(nj)). -/
theorem expansion (hj : 0 < j) (hjn : j ≤ n) :
    Cost n (P n j) (j + ∑ i ∈ Finset.range (layers n j), degreeAt n j i)
      (exp (993 * √((n:ℝ)*j))) := by
  let k := ∑ i ∈ Finset.range (layers n j), degreeAt n j i
  have hk : (k:ℝ) ≤ 165 * √((n:ℝ)*j) :=
    (Nat.cast_le.mpr (Nat.le_add_left k j)).trans (total_degree hj hjn)
  apply ((rootsCost (n:=n) j le_rfl).mul (bandsCost hj _ le_rfl)).relax le_rfl
  have h7 : (7:ℝ) ≤ exp 6 := by linarith [add_one_le_exp 6]
  calc
    _ ≤ exp (3 * √((n:ℝ)*j)) * (exp 6)^k :=
      mul_le_mul (rootsBound hj hjn) (pow_le_pow_left₀ (by norm_num) h7 k)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith

end RangeParity.CoeffNorm
