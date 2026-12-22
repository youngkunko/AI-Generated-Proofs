import RangeParity.Verification
import Mathlib.Data.Fintype.EquivFin

/-!
# Enumerating a finite family of mask plans

The finite-index witness keeps the original signed coefficients and
request plans together. A fixed scalar can be moved through the decoder,
including its hard cap, without changing the law of any sample.
-/
noncomputable section
namespace RangeParity.TermIndex
open Finset MaskImplementation

variable {I : Type*} {A V : Type*} [DecidableEq A]

/-- Enumerate only the terms in s. This also covers the empty family. -/
def idx (s : Finset I) (i : Fin s.card) : I := (s.equivFin.symm i).val

theorem idx_mem (s : Finset I) (i : Fin s.card) : idx s i ∈ s :=
  (s.equivFin.symm i).property

theorem sum_reindex (s : Finset I) (f : I → ℝ) :
    ∑ i, f (idx s i) = ∑ i ∈ s, f i := by
  calc
    _ = ∑ i : ↥s, f i.val := Fintype.sum_equiv s.equivFin.symm _ _ (fun _ => rfl)
    _ = _ := sum_coe_sort s f

abbrev coeff (s : Finset I) (c : I → ℝ) (i : Fin s.card) := c (idx s i)
abbrev plans (s : Finset I) (r : I → Plan A V) (i : Fin s.card) := r (idx s i)

theorem requests (s : Finset I) (r : I → Plan A V) {mem : A → Option V} {d : ℕ}
    (h : ∀ i ∈ s, (need ((r i).run mem)).card ≤ d) :
    ∀ i ∈ univ, (need ((plans s r i).run mem)).card ≤ d :=
  fun i _ => h (idx s i) (idx_mem s i)

theorem values (s : Finset I) (r : I → Plan A V) {mem : A → Option V}
    (h : ∀ i ∈ s, |value ((r i).run mem)| ≤ 1) :
    ∀ i ∈ univ, |value ((plans s r i).run mem)| ≤ 1 :=
  fun i _ => h (idx s i) (idx_mem s i)

theorem mass_eq (s : Finset I) (c : I → ℝ) :
    ∑ i, |coeff s c i| = ∑ i ∈ s, |c i| :=
  sum_reindex s (fun i => |c i|)

theorem mass (s : Finset I) (c : I → ℝ) {L : ℝ} (h : ∑ i ∈ s, |c i| ≤ L) :
    ∑ i, |coeff s c i| ≤ L :=
  (mass_eq s c).trans_le h

theorem weighted_sum (s : Finset I) (c : I → ℝ) (r : I → Plan A V) (mem : A → Option V) :
    ∑ i, coeff s c i * value ((plans s r i).run mem) =
      ∑ i ∈ s, c i * value ((r i).run mem) :=
  sum_reindex s (fun i => c i * value ((r i).run mem))

theorem decoder_eq (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (p : ℝ) (mem : A → Option V) :
    decoder p mem univ (coeff s c) (plans s r) = decoder p mem s c r := by
  funext R
  exact sum_reindex s (fun i => c i * term p (r i) mem R)

/-- Scaling does not change the plan's control flow or the requested set. -/
theorem decoder_scale (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (a p : ℝ) (mem : A → Option V) :
    decoder p mem s (fun i => a * c i) r = fun R => a * decoder p mem s c r R := by
  funext R
  simp only [decoder, mul_sum, mul_assoc]

omit [DecidableEq A] in
theorem capped_scale (budget : ℕ) (a : ℝ) (f : Finset A → ℝ) :
    capped budget (fun R => a * f R) = fun R => a * capped budget f R := by
  funext R
  unfold capped
  split <;> simp

theorem expect_scale (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (a p : ℝ) (mem : A → Option V) (xs : List A) (budget : ℕ) :
    Mask.expect p xs (capped budget (decoder p mem s (fun i => a * c i) r)) =
      a * Mask.expect p xs (capped budget (decoder p mem s c r)) := by
  rw [decoder_scale, capped_scale, Verification.scale_expect]

/-- The following identities are stated directly with the coefficients
and plans needed in a finite SecondMask witness. -/
theorem scaled_mass (s : Finset I) (c : I → ℝ) (a : ℝ) :
    ∑ i, |a * coeff s c i| = |a| * ∑ i ∈ s, |c i| := by
  simp only [abs_mul, ← mul_sum, mass_eq]

theorem signed_mass (s : Finset I) (c : I → ℝ) {a L : ℝ} (ha : |a| = 1)
    (h : ∑ i ∈ s, |c i| ≤ L) :
    ∑ i, |a * coeff s c i| ≤ L := by
  rw [scaled_mass, ha, one_mul]
  exact h

theorem scaled_sum (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (a : ℝ) (mem : A → Option V) :
    ∑ i, (a * coeff s c i) * value ((plans s r i).run mem) =
      a * ∑ i ∈ s, c i * value ((r i).run mem) := by
  simp only [mul_assoc, ← mul_sum, weighted_sum]

theorem scaled_decoder (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (a p : ℝ) (mem : A → Option V) :
    decoder p mem univ (fun i => a * coeff s c i) (plans s r) =
      fun R => a * decoder p mem s c r R := by
  rw [decoder_scale, decoder_eq]

theorem scaled_tape (s : Finset I) (c : I → ℝ) (r : I → Plan A V)
    (a p : ℝ) (mem : A → Option V) (xs : List A) (budget : ℕ) :
    Mask.expect p xs (capped budget
      (decoder p mem univ (fun i => a * coeff s c i) (plans s r))) =
      a * Mask.expect p xs (capped budget (decoder p mem s c r)) := by
  rw [expect_scale, decoder_eq]

end RangeParity.TermIndex

