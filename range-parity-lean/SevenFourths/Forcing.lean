import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing on an independent sample of tokens

A tape `S` contains each token of a finite type independently with
probability `p`; a tape is a function to `Bool`. The forced weight of a set
`R` is `Z_R = p^{-|R|} 1[R ⊆ S]` (Fact *Forcing* of the seven-fourths note):

* `E Z_R = 1`,
* `E (Z_R Z_R') = p^{-|R ∩ R'|} = ∑_{I ⊆ R ∩ R'} (p⁻¹ - 1)^{|I|}`,
* if `R = R₁ ∪ R₂` with `R₁ ⊆ B` and `R₂` disjoint from `B`, then
  conditioning on `S ∩ B` replaces `Z_R` by `Z_{R₁}`. We state this as
  `E (φ Z_R) = E (φ Z_{R₁})` for every `φ` that depends only on `S ∩ B`.

The second moment of a weighted family of forced sets is then written as an
exact sum over nonempty common subsets, which is the form used in the
second-moment lemma.
-/

noncomputable section
namespace RangeParity.SevenFourths.Forcing
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product weight of a tape. -/
def weight (p : ℝ) (S : ι → Bool) : ℝ := ∏ i, if S i then p else 1 - p

/-- Expectation over the tape. -/
def E (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ S, weight p S * f S

omit [DecidableEq ι] in
theorem weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : ι → Bool) :
    0 ≤ weight p S :=
  prod_nonneg fun i _ => by split <;> linarith

theorem E_prod (p : ℝ) (g : ι → Bool → ℝ) :
    E p (fun S => ∏ i, g i (S i)) = ∏ i, (p * g i true + (1 - p) * g i false) := by
  unfold E weight
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => (if b then p else 1 - p) * g i b)]
  simp

theorem E_one (p : ℝ) : E p (ι := ι) (fun _ => 1) = 1 := by
  have h := E_prod (ι := ι) p (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at h
  rw [h]
  simp

theorem E_add (p : ℝ) (f g : (ι → Bool) → ℝ) :
    E p (fun S => f S + g S) = E p f + E p g := by
  simp [E, mul_add, sum_add_distrib]

theorem E_mul (p a : ℝ) (f : (ι → Bool) → ℝ) :
    E p (fun S => a * f S) = a * E p f := by
  simp [E, mul_sum, mul_left_comm]

theorem E_sum {Q : Type*} (p : ℝ) (s : Finset Q) (f : Q → (ι → Bool) → ℝ) :
    E p (fun S => ∑ q ∈ s, f q S) = ∑ q ∈ s, E p (f q) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → ℝ}
    (h : ∀ S, f S ≤ g S) : E p f ≤ E p g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (weight_nonneg h0 h1 S)

/-- `1[R ⊆ S]` as a product of coordinate tests. -/
def hit (R : Finset ι) (S : ι → Bool) : ℝ :=
  ∏ i, if (i ∈ R → S i = true) then 1 else 0

/-- The forced weight `Z_R`. -/
def Z (p : ℝ) (R : Finset ι) (S : ι → Bool) : ℝ := (p ^ R.card)⁻¹ * hit R S

theorem hit_eq (R : Finset ι) (S : ι → Bool) :
    hit R S = if ∀ i ∈ R, S i = true then 1 else 0 := by
  unfold hit
  rw [prod_boole]
  simp

theorem prob_hit (p : ℝ) (R : Finset ι) : E p (hit R) = p ^ R.card := by
  have h := E_prod p (fun i b => if (i ∈ R → b = true) then (1:ℝ) else 0)
  unfold hit
  rw [h]
  trans ∏ i, (if i ∈ R then p else 1)
  · exact Fintype.prod_congr _ _ fun i => by by_cases hi : i ∈ R <;> simp [hi]
  · rw [prod_ite_mem univ R, univ_inter, prod_const]

theorem E_Z {p : ℝ} (hp : p ≠ 0) (R : Finset ι) : E p (Z p R) = 1 := by
  unfold Z
  rw [E_mul, prob_hit]
  exact inv_mul_cancel₀ (pow_ne_zero _ hp)

theorem hit_mul (R R' : Finset ι) (S : ι → Bool) :
    hit R S * hit R' S = hit (R ∪ R') S := by
  have hu : (∀ i ∈ R ∪ R', S i = true) ↔
      (∀ i ∈ R, S i = true) ∧ (∀ i ∈ R', S i = true) := by
    simp only [mem_union, or_imp, forall_and]
  rw [hit_eq, hit_eq, hit_eq]
  by_cases h : ∀ i ∈ R, S i = true <;> by_cases h' : ∀ i ∈ R', S i = true
  · rw [if_pos h, if_pos h', if_pos (hu.mpr ⟨h, h'⟩), one_mul]
  · rw [if_pos h, if_neg h', if_neg (fun x => h' (hu.mp x).2), mul_zero]
  · rw [if_neg h, if_neg (fun x => h (hu.mp x).1), zero_mul]
  · rw [if_neg h, if_neg (fun x => h (hu.mp x).1), zero_mul]

theorem Z_mul (p : ℝ) (R R' : Finset ι) (S : ι → Bool) :
    Z p R S * Z p R' S = ((p ^ R.card)⁻¹ * (p ^ R'.card)⁻¹) * hit (R ∪ R') S := by
  unfold Z
  rw [← hit_mul]
  ring

/-- `E (Z_R Z_R') = p^{-|R ∩ R'|}`. -/
theorem E_Z_mul {p : ℝ} (hp : p ≠ 0) (R R' : Finset ι) :
    E p (fun S => Z p R S * Z p R' S) = (p ^ (R ∩ R').card)⁻¹ := by
  simp_rw [Z_mul p]
  rw [E_mul, prob_hit]
  have hc := card_union_add_card_inter R R'
  have hpow : p ^ (R ∪ R').card * p ^ (R ∩ R').card = p ^ R.card * p ^ R'.card := by
    rw [← pow_add, ← pow_add, hc]
  have h1 : p ^ (R ∩ R').card ≠ 0 := pow_ne_zero _ hp
  have h2 : p ^ R.card ≠ 0 := pow_ne_zero _ hp
  have h3 : p ^ R'.card ≠ 0 := pow_ne_zero _ hp
  field_simp
  linear_combination hpow

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse power as a sum over subsets of the intersection. -/
theorem inv_pow_eq_sum (p : ℝ) (A : Finset ι) :
    (p ^ A.card)⁻¹ = ∑ I ∈ A.powerset, (p⁻¹ - 1) ^ I.card := by
  have h := Finset.sum_pow_mul_eq_add_pow (p⁻¹ - 1) (1:ℝ) A
  simp only [one_pow, mul_one] at h
  rw [h, sub_add_cancel, inv_pow]

/-! ## Conditioning on the tape inside a set `B` -/

section Indep
variable (B : Finset ι)

/-- `f` is a function of `S ∩ B`. -/
def Inside (f : (ι → Bool) → ℝ) : Prop := ∀ S S', (∀ i ∈ B, S i = S' i) → f S = f S'

/-- `g` is a function of `S \ B`. -/
def Outside (g : (ι → Bool) → ℝ) : Prop := ∀ S S', (∀ i, i ∉ B → S i = S' i) → g S = g S'

private abbrev split : (ι → Bool) ≃ ((i : {i // i ∈ B}) → Bool) × ((i : {i // i ∉ B}) → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ B) (fun _ => Bool)

omit [Fintype ι] in
private theorem split_symm_in (a : (i : {i // i ∈ B}) → Bool) (c : (i : {i // i ∉ B}) → Bool)
    (i : ι) (hi : i ∈ B) : (split B).symm (a, c) i = a ⟨i, hi⟩ := by
  simp [split, Equiv.piEquivPiSubtypeProd, hi]

omit [Fintype ι] in
private theorem split_symm_out (a : (i : {i // i ∈ B}) → Bool) (c : (i : {i // i ∉ B}) → Bool)
    (i : ι) (hi : i ∉ B) : (split B).symm (a, c) i = c ⟨i, hi⟩ := by
  simp [split, Equiv.piEquivPiSubtypeProd, hi]

private theorem weight_split (p : ℝ) (a : (i : {i // i ∈ B}) → Bool)
    (c : (i : {i // i ∉ B}) → Bool) :
    weight p ((split B).symm (a, c)) = weight p a * weight p c := by
  unfold weight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ B)]
  congr 1
  · refine Finset.prod_congr ?_ fun i _ => ?_
    · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    · rw [split_symm_in B a c i i.2]
  · refine Finset.prod_congr ?_ fun i _ => ?_
    · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    · rw [split_symm_out B a c i i.2]

/-- Independence of the tape inside and outside `B`. -/
theorem E_indep (p : ℝ) {f g : (ι → Bool) → ℝ} (hf : Inside B f) (hg : Outside B g) :
    E p (fun S => f S * g S) = E p f * E p g := by
  classical
  let a₀ : (i : {i // i ∈ B}) → Bool := fun _ => false
  let c₀ : (i : {i // i ∉ B}) → Bool := fun _ => false
  let F := fun a => f ((split B).symm (a, c₀))
  let G := fun c => g ((split B).symm (a₀, c))
  have hF : ∀ a c, f ((split B).symm (a, c)) = F a := fun a c =>
    hf _ _ fun i hi => by rw [split_symm_in B a c i hi, split_symm_in B a c₀ i hi]
  have hG : ∀ a c, g ((split B).symm (a, c)) = G c := fun a c =>
    hg _ _ fun i hi => by rw [split_symm_out B a c i hi, split_symm_out B a₀ c i hi]
  have expand : ∀ φ : (ι → Bool) → ℝ, E p φ =
      ∑ x : ((i : {i // i ∈ B}) → Bool) × ((i : {i // i ∉ B}) → Bool),
        weight p ((split B).symm x) * φ ((split B).symm x) := fun φ =>
    (Equiv.sum_comp (split B).symm (fun S : ι → Bool => weight p S * φ S)).symm
  have ha : ∑ a : (i : {i // i ∈ B}) → Bool, weight p a = 1 := by
    simpa [E] using E_one (ι := {i // i ∈ B}) p
  have hc : ∑ c : (i : {i // i ∉ B}) → Bool, weight p c = 1 := by
    simpa [E] using E_one (ι := {i // i ∉ B}) p
  rw [expand, expand f, expand g]
  simp only [Fintype.sum_prod_type, weight_split, hF, hG]
  have e1 : ∀ a, ∑ c : (i : {i // i ∉ B}) → Bool, weight p a * weight p c * (F a * G c) =
      (weight p a * F a) * ∑ c : (i : {i // i ∉ B}) → Bool, weight p c * G c := fun a => by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  have e2 : ∀ a, ∑ c : (i : {i // i ∉ B}) → Bool, weight p a * weight p c * F a =
      weight p a * F a := fun a => by
    rw [← sum_mul, ← mul_sum, hc]; ring
  have e3 : ∑ a : (i : {i // i ∈ B}) → Bool, ∑ c : (i : {i // i ∉ B}) → Bool,
      weight p a * weight p c * G c = ∑ c : (i : {i // i ∉ B}) → Bool, weight p c * G c := by
    rw [sum_comm]
    simp_rw [← sum_mul, ha, one_mul]
  simp_rw [e1, e2, e3, ← sum_mul]

theorem hit_inside {R : Finset ι} (hR : R ⊆ B) : Inside B (hit R) := by
  intro S S' h
  rw [hit_eq, hit_eq]
  have : (∀ i ∈ R, S i = true) ↔ (∀ i ∈ R, S' i = true) :=
    ⟨fun hs i hi => (h i (hR hi)) ▸ hs i hi, fun hs i hi => (h i (hR hi)).symm ▸ hs i hi⟩
  simp only [this]

theorem hit_outside {R : Finset ι} (hR : Disjoint R B) : Outside B (hit R) := by
  intro S S' h
  rw [hit_eq, hit_eq]
  have hn : ∀ i ∈ R, i ∉ B := fun i hi hb => Finset.disjoint_left.mp hR hi hb
  have : (∀ i ∈ R, S i = true) ↔ (∀ i ∈ R, S' i = true) :=
    ⟨fun hs i hi => (h i (hn i hi)) ▸ hs i hi, fun hs i hi => (h i (hn i hi)).symm ▸ hs i hi⟩
  simp only [this]

/-- **Conditional forcing.** Forcing a set outside `B` has conditional mean
one given the tape inside `B`. -/
theorem E_condition {p : ℝ} (hp : p ≠ 0) {φ : (ι → Bool) → ℝ} (hφ : Inside B φ)
    {R₁ R₂ : Finset ι} (h₁ : R₁ ⊆ B) (h₂ : Disjoint R₂ B) :
    E p (fun S => φ S * Z p (R₁ ∪ R₂) S) = E p (fun S => φ S * Z p R₁ S) := by
  have hd : Disjoint R₁ R₂ :=
    Finset.disjoint_of_subset_left h₁ h₂.symm
  have hz : ∀ S, Z p (R₁ ∪ R₂) S = Z p R₁ S * Z p R₂ S := by
    intro S
    unfold Z
    rw [← hit_mul, card_union_of_disjoint hd, pow_add, mul_inv]
    ring
  simp_rw [hz, ← mul_assoc]
  have hin : Inside B (fun S => φ S * Z p R₁ S) := by
    intro S S' h
    simp only [Z]
    rw [hφ S S' h, hit_inside B h₁ S S' h]
  have hout : Outside B (Z p R₂) := by
    intro S S' h
    simp only [Z]
    rw [hit_outside B h₂ S S' h]
  rw [E_indep B p hin hout, E_Z hp, mul_one]

end Indep

/-! ## The second moment of a weighted family of forced sets -/

section Second
variable {Q : Type*} [Fintype Q]

/-- `Y = ∑_q c_q Z_{R_q}`, the forced mass of a weighted set of paths. -/
def Y (p : ℝ) (c : Q → ℝ) (R : Q → Finset ι) (S : ι → Bool) : ℝ := ∑ q, c q * Z p (R q) S

theorem E_Y {p : ℝ} (hp : p ≠ 0) (c : Q → ℝ) (R : Q → Finset ι) :
    E p (Y p c R) = ∑ q, c q := by
  unfold Y
  rw [E_sum]
  simp_rw [E_mul, E_Z hp, mul_one]

/-- Exact variance: a sum over the nonempty subsets that two paths share. -/
theorem var_Y {p : ℝ} (hp : p ≠ 0) (c : Q → ℝ) (R : Q → Finset ι) :
    E p (fun S => Y p c R S ^ 2) - E p (Y p c R) ^ 2 =
      ∑ q, ∑ q', c q * c q' *
        ∑ I ∈ ((R q ∩ R q').powerset.filter fun I => I.Nonempty), (p⁻¹ - 1) ^ I.card := by
  rw [E_Y hp]
  have hsq : ∀ S, Y p c R S ^ 2 = ∑ q, ∑ q', c q * c q' * (Z p (R q) S * Z p (R q') S) := by
    intro S
    unfold Y
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun q _ => sum_congr rfl fun q' _ => by ring
  simp_rw [hsq]
  rw [E_sum]
  simp_rw [E_sum, E_mul, E_Z_mul hp, inv_pow_eq_sum p]
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q' _ => ?_
  rw [← mul_sub_one]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not ((R q ∩ R q').powerset)
    (fun I => I.Nonempty) (fun I => (p⁻¹ - 1) ^ I.card)
  have hempty : ((R q ∩ R q').powerset.filter fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [hempty, sum_singleton, card_empty, pow_zero] at hsplit
  linarith

/-- **Second moment.** If every nonempty subset `I` of a path's set is
contained in the sets of other paths with total weight at most
`F (ε p)^{|I|}`, then `Var Y ≤ F ∑_q c_q ∑_{∅ ≠ I ⊆ R_q} ε^{|I|}`. -/
theorem var_le {p ε F : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hF : 0 ≤ F)
    (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q) (R : Q → Finset ι)
    (overlap : ∀ q, ∀ I ⊆ R q, I.Nonempty →
      ∑ q', c q' * (if I ⊆ R q' then 1 else 0) ≤ F * (ε * p) ^ I.card) :
    E p (fun S => Y p c R S ^ 2) - E p (Y p c R) ^ 2 ≤
      F * ∑ q, c q * ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty), ε ^ I.card := by
  rw [var_Y hp0.ne']
  have ha : 0 ≤ p⁻¹ - 1 := by
    rw [sub_nonneg]; exact one_le_inv₀ hp0 |>.mpr hp1
  have swap : ∀ q, ∑ q', c q * c q' *
      ∑ I ∈ ((R q ∩ R q').powerset.filter fun I => I.Nonempty), (p⁻¹ - 1) ^ I.card =
      c q * ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty),
        (p⁻¹ - 1) ^ I.card * ∑ q', c q' * (if I ⊆ R q' then 1 else 0) := by
    intro q
    have hf : ∀ q', ((R q ∩ R q').powerset.filter fun I => I.Nonempty) =
        ((R q).powerset.filter fun I => I.Nonempty).filter fun I => I ⊆ R q' := by
      intro q'
      ext I
      simp only [mem_filter, mem_powerset, subset_inter_iff]
      tauto
    calc ∑ q', c q * c q' *
          ∑ I ∈ ((R q ∩ R q').powerset.filter fun I => I.Nonempty), (p⁻¹ - 1) ^ I.card
        = ∑ q', ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty),
            c q * ((p⁻¹ - 1) ^ I.card * (c q' * (if I ⊆ R q' then 1 else 0))) := by
          refine sum_congr rfl fun q' _ => ?_
          rw [hf q', sum_filter, mul_sum]
          refine sum_congr rfl fun I _ => ?_
          split_ifs <;> ring
      _ = ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty), ∑ q',
            c q * ((p⁻¹ - 1) ^ I.card * (c q' * (if I ⊆ R q' then 1 else 0))) := sum_comm
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun I _ => ?_
          rw [mul_sum, mul_sum]
  rw [sum_congr rfl fun q _ => swap q, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have key : ∀ I ∈ ((R q).powerset.filter fun I => I.Nonempty),
      c q * ((p⁻¹ - 1) ^ I.card * ∑ q', c q' * (if I ⊆ R q' then 1 else 0)) ≤
        F * (c q * ε ^ I.card) := by
    intro I hI
    obtain ⟨hIsub, hIne⟩ := mem_filter.mp hI
    have hov := overlap q I (mem_powerset.mp hIsub) hIne
    have hk : (p⁻¹ - 1) ^ I.card * (ε * p) ^ I.card ≤ ε ^ I.card := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg ha (mul_nonneg hε hp0.le))
      have : (p⁻¹ - 1) * (ε * p) = ε * (1 - p) := by field_simp
      rw [this]
      nlinarith
    calc c q * ((p⁻¹ - 1) ^ I.card * ∑ q', c q' * (if I ⊆ R q' then 1 else 0))
        ≤ c q * ((p⁻¹ - 1) ^ I.card * (F * (ε * p) ^ I.card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hov (pow_nonneg ha _)) (hc q)
      _ = F * (c q * ((p⁻¹ - 1) ^ I.card * (ε * p) ^ I.card)) := by ring
      _ ≤ F * (c q * ε ^ I.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (hc q)) hF
  calc c q * ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty),
        (p⁻¹ - 1) ^ I.card * ∑ q', c q' * (if I ⊆ R q' then 1 else 0)
      = ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty),
        c q * ((p⁻¹ - 1) ^ I.card * ∑ q', c q' * (if I ⊆ R q' then 1 else 0)) := by
          rw [mul_sum]
    _ ≤ ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty), F * (c q * ε ^ I.card) :=
          sum_le_sum key
    _ = F * (c q * ∑ I ∈ ((R q).powerset.filter fun I => I.Nonempty), ε ^ I.card) := by
          rw [mul_sum, mul_sum]
end Second

/-! ## Cauchy–Schwarz on the tape -/

theorem cauchy_schwarz {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f g : (ι → Bool) → ℝ) :
    E p (fun S => f S * g S) ^ 2 ≤ E p (fun S => f S ^ 2) * E p (fun S => g S ^ 2) := by
  have hw := weight_nonneg (ι := ι) h0 h1
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun S => Real.sqrt (weight p S) * f S)
    (fun S => Real.sqrt (weight p S) * g S)
  have e : ∀ S, Real.sqrt (weight p S) * Real.sqrt (weight p S) = weight p S := fun S => Real.mul_self_sqrt (hw S)
  unfold E
  have l : ∑ S, weight p S * (f S * g S) =
      ∑ S, Real.sqrt (weight p S) * f S * (Real.sqrt (weight p S) * g S) :=
    sum_congr rfl fun S _ => by
      rw [show Real.sqrt (weight p S) * f S * (Real.sqrt (weight p S) * g S) =
        (Real.sqrt (weight p S) * Real.sqrt (weight p S)) * (f S * g S) by ring, e S]
  have r1 : ∑ S, weight p S * f S ^ 2 = ∑ S, (Real.sqrt (weight p S) * f S) ^ 2 :=
    sum_congr rfl fun S _ => by rw [mul_pow, Real.sq_sqrt (hw S)]
  have r2 : ∑ S, weight p S * g S ^ 2 = ∑ S, (Real.sqrt (weight p S) * g S) ^ 2 :=
    sum_congr rfl fun S _ => by rw [mul_pow, Real.sq_sqrt (hw S)]
  rw [l, r1, r2]
  exact h

end RangeParity.SevenFourths.Forcing
