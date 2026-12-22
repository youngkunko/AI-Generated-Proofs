import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Finite butterfly moments and advice

A query batch has type `Q`. Its selected visits have type `I`, for example the
product of selected query indices and layers. The public map `edge` assigns
an edge to each visit. The hidden input is the entire array of edge bits.
-/
noncomputable section
namespace RangeParity.Moment
open Finset
variable {X Y E I Q M : Type*}

def mean [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

lemma mean_mono [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma mean_comm [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

lemma mean_mul [Fintype X] (a : ℝ) (f : X → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_left_comm]

lemma pow_mean [Fintype Q] (f : Q → ℝ) (h : ℕ) :
    mean f ^ h = mean (fun q : Fin h → Q => ∏ j, f (q j)) := by
  have hs := Fintype.prod_sum (κ := fun _ : Fin h => Q) (fun _ q => f q)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
  simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow, inv_pow, hs]

section Signs
variable [Fintype E] [DecidableEq E] [Fintype I]

def sign (b : Bool) : ℝ := if b then -1 else 1

def chi (edge : I → E) (x : E → Bool) : ℝ := ∏ i, sign (x (edge i))

def multiplicity (edge : I → E) (e : E) : ℕ :=
  (Finset.univ.filter fun i => edge i = e).card

lemma chi_by_edge (edge : I → E) (x : E → Bool) :
    chi edge x = ∏ e, sign (x e) ^ multiplicity edge e := by
  simpa only [chi, multiplicity, Finset.prod_const] using
    (Finset.prod_fiberwise' univ edge (fun e => sign (x e))).symm

theorem odd_orthogonality (edge : I → E) (e : E)
    (he : Odd (multiplicity edge e)) : mean (chi edge) = 0 := by
  have hz : (∑ b : Bool, sign b ^ multiplicity edge e) = 0 := by
    simp [Fintype.sum_bool, sign, he.neg_one_pow]
  have hsum : (∑ x, chi edge x) = ∏ a, ∑ b : Bool, sign b ^ multiplicity edge a := by
    simp_rw [chi_by_edge]
    exact (Fintype.prod_sum (κ := fun _ : E => Bool)
      (fun a b => sign b ^ multiplicity edge a)).symm
  rw [mean, hsum, Finset.prod_eq_zero (mem_univ e) hz, mul_zero]

theorem private_orthogonality (edge : I → E) (i : I)
    (hi : ∀ j, edge j = edge i → j = i) : mean (chi edge) = 0 := by
  classical
  have h : (univ.filter fun j => edge j = edge i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hi j, fun hj => by rw [hj]⟩
  apply odd_orthogonality edge (edge i)
  rw [multiplicity, h, card_singleton]
  exact odd_one

theorem orthogonality (edge : I → E) :
    mean (chi edge) = if ∀ e, Even (multiplicity edge e) then 1 else 0 := by
  split
  · rename_i hev
    have hone : ∀ x, chi edge x = 1 := by
      intro x
      rw [chi_by_edge]
      apply Finset.prod_eq_one
      intro e _
      cases he : x e <;> simp [sign, (hev e).neg_one_pow]
    have hne : (Fintype.card (E → Bool) : ℝ) ≠ 0 := by positivity
    simp [mean, hone, hne]
  · rename_i h
    obtain ⟨e, he⟩ := not_forall.mp h
    exact odd_orthogonality edge e (Nat.not_even_iff_odd.mp he)
end Signs

section Expansion

variable [Fintype E] [DecidableEq E] [Fintype I] [Fintype Q] {h : ℕ}

def visits (edge : Q → I → E) (qs : Fin h → Q) (p : Fin h × I) : E :=
  edge (qs p.1) p.2

def corr (edge : Q → I → E) (g : Q → ℝ) (x : E → Bool) : ℝ :=
  mean (fun q => g q * chi (edge q) x)

theorem moment_expansion (hh : Even h) (edge : Q → I → E) (g : Q → ℝ) :
    mean (fun x => |corr edge g x| ^ h) =
      mean (fun qs : Fin h → Q => (∏ j, g (qs j)) * mean (chi (visits edge qs))) := by
  simp_rw [hh.pow_abs, corr, pow_mean, Finset.prod_mul_distrib]
  rw [mean_comm]
  simp_rw [mean_mul]
  unfold chi
  simp only [Fintype.prod_prod_type, visits]

theorem even_moment (hh : Even h) (edge : Q → I → E) (g : Q → ℝ) :
    mean (fun x => |corr edge g x| ^ h) =
      mean (fun qs : Fin h → Q =>
        if ∀ e, Even (multiplicity (visits edge qs) e) then ∏ j, g (qs j) else 0) := by
  simp only [moment_expansion hh, orthogonality, mul_ite, mul_one, mul_zero]

/-- The graph-specific assumption is `privateEdge`.
No regularity condition is imposed on the hidden labels. -/
theorem moment_le_bad (hh : Even h) (edge : Q → I → E) (g : Q → ℝ)
    (reg : Q → Prop) (bad : (Fin h → Q) → Prop) [DecidablePred bad]
    (hg : ∀ q, |g q| ≤ 1) (hs : ∀ q, g q ≠ 0 → reg q)
    (privateEdge : ∀ qs, (∀ j, reg (qs j)) → ¬ bad qs →
      ∃ i, ∀ j, visits edge qs j = visits edge qs i → j = i) :
    mean (fun x => |corr edge g x| ^ h) ≤
      mean (fun qs => if bad qs then 1 else 0) := by
  rw [moment_expansion hh]
  apply mean_mono
  intro qs
  by_cases hb : bad qs
  · rw [if_pos hb, orthogonality]
    split
    · rw [mul_one]
      apply (le_abs_self _).trans
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hg _)
    · simp
  · rw [if_neg hb]
    by_cases hr : ∀ j, reg (qs j)
    · obtain ⟨i, hi⟩ := privateEdge qs hr hb
      rw [private_orthogonality _ i hi, mul_zero]
    · obtain ⟨j, hj⟩ := not_forall.mp hr
      have hz : g (qs j) = 0 := by
        by_contra hne
        exact hj (hs _ hne)
      rw [Finset.prod_eq_zero (mem_univ j) hz, zero_mul]

end Expansion

section Advice
variable [Fintype X] [Nonempty X] [Fintype M] {h : ℕ} {B : ℝ}

lemma mean_pow_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ℕ) :
    mean f ^ h ≤ mean (fun x => f x ^ h) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have hw : ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1 := by simp [hn]
  have hj := (convexOn_pow (𝕜 := ℝ) h).map_sum_le (p := f)
    (fun _ _ => by positivity) hw (fun x _ => hf x)
  simpa only [smul_eq_mul, ← Finset.mul_sum, mean] using hj

/-- Alice may pick any message as a function of the hidden input. -/
theorem advice_bound (f : M → X → ℝ) (choose : X → M)
    (hb : ∀ m, mean (fun x => |f m x| ^ h) ≤ B) :
    mean (fun x => |f (choose x) x|) ^ h ≤ (Fintype.card M : ℝ) * B := by
  apply (mean_pow_le _ (fun _ => abs_nonneg _) h).trans
  calc
    _ ≤ mean (fun x => ∑ m, |f m x| ^ h) := by
      apply mean_mono
      intro x
      exact Finset.single_le_sum (f := fun m => |f m x| ^ h)
        (fun _ _ => by positivity) (mem_univ (choose x))
    _ = ∑ m, mean (fun x => |f m x| ^ h) := by
      simp only [mean, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : M, B := Finset.sum_le_sum fun m _ => hb m
    _ = _ := by simp

end Advice

/-- The same argument bounds the expected pointwise maximum. -/
theorem sup_bound [Fintype X] [Nonempty X] [Fintype M] [Nonempty M]
    {h : ℕ} {B : ℝ} (f : M → X → ℝ)
    (hb : ∀ m, mean (fun x => |f m x| ^ h) ≤ B) :
    mean (fun x => (univ : Finset M).sup' univ_nonempty (fun m => |f m x|)) ^ h ≤
      (Fintype.card M : ℝ) * B := by
  classical
  have hs := fun x => Finset.exists_mem_eq_sup' (s := (univ : Finset M))
    univ_nonempty (fun m => |f m x|)
  choose choose _ he using hs
  simp_rw [he]
  exact advice_bound f choose hb

/-- The advice can depend arbitrarily on the hidden bits. Each candidate
decoder must be fixed before taking the moment over those bits. -/
theorem butterfly_advice [Fintype E] [DecidableEq E] [Fintype I] [Fintype Q]
    [Fintype M] {h : ℕ} (hh : Even h) (edge : Q → I → E) (g : M → Q → ℝ)
    (choose : (E → Bool) → M) (reg : Q → Prop)
    (bad : (Fin h → Q) → Prop) [DecidablePred bad]
    (hg : ∀ m q, |g m q| ≤ 1) (hs : ∀ m q, g m q ≠ 0 → reg q)
    (privateEdge : ∀ qs, (∀ j, reg (qs j)) → ¬ bad qs →
      ∃ i, ∀ j, visits edge qs j = visits edge qs i → j = i) :
    mean (fun x => |corr edge (g (choose x)) x|) ^ h ≤
      (Fintype.card M : ℝ) * mean (fun qs => if bad qs then 1 else 0) :=
  advice_bound (fun m => corr edge (g m)) choose
    (fun m => moment_le_bad hh edge (g m) reg bad (hg m) (hs m) privateEdge)

end RangeParity.Moment
