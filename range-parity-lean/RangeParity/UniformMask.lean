import RangeParity.Mask
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Public digits for a finite sample

Draw a uniform digit at every address. The restriction to any fixed support
has the independent mask law. In particular the support need not be made
public, and can vary with the hidden row.
-/

noncomputable section
namespace RangeParity.Mask
open Finset

variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D] [DecidableEq D]

/-- A sample on an active set, using a seed on the whole address space. -/
def draw (hit : D) (s : A → D) (U : Finset A) : Finset A :=
  U.filter fun a => s a = hit

omit [DecidableEq A] [Fintype A] [Fintype D] in
theorem draw_subset (hit : D) (s : A → D) (U : Finset A) :
    draw hit s U ⊆ U := filter_subset _ _

omit [Fintype A] [Fintype D] in
private theorem draw_update (hit : D) (s : A → D) (d : D) {a : A} {U : Finset A}
    (ha : a ∉ U) :
    draw hit (Function.update s a d) (insert a U) =
      if d = hit then insert a (draw hit s U) else draw hit s U := by
  split <;> rename_i hd <;> ext b <;> by_cases he : b = a
  · simp [draw, he, hd]
  · simp [draw, he, Function.update_of_ne]
  · simp [draw, he, hd, ha]
  · simp [draw, he, Function.update_of_ne]

omit [DecidableEq D] in
private theorem swap_sum (a : A) (g : (A → D) → ℝ) :
    (∑ s : A → D, ∑ d : D, g (Function.update s a d)) =
      ∑ s : A → D, ∑ _ : D, g s := by
  let swap : (A → D) × D → (A → D) × D :=
    fun z => (Function.update z.1 a z.2, z.1 a)
  have hi : Function.Involutive swap := by
    rintro ⟨s,d⟩
    simp [swap, Function.update_idem]
  simpa only [Fintype.sum_prod_type, swap] using
    Fintype.sum_equiv hi.toPerm (fun z => g (swap z).1) (fun z => g z.1) (fun _ => rfl)

omit [DecidableEq D] in
private theorem refresh [Nonempty D] (a : A) (g : (A → D) → ℝ) :
    (∑ s, g s) = ∑ s : A → D, (Fintype.card D : ℝ)⁻¹ *
      ∑ d : D, g (Function.update s a d) := by
  have hn : (Fintype.card D : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos (α := D))).ne'
  rw [← mul_sum, swap_sum a g]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]

private theorem one_digit (hit : D) (x y : ℝ) :
    (Fintype.card D : ℝ)⁻¹ * (∑ d, if d = hit then x else y) =
      (Fintype.card D : ℝ)⁻¹ * x + (1 - (Fintype.card D : ℝ)⁻¹) * y := by
  haveI : Nonempty D := ⟨hit⟩
  have hn : (Fintype.card D : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos (α := D))).ne'
  have hs : (∑ d, if d = hit then x else y) =
      (∑ d, if d = hit then x-y else 0) + ∑ _ : D, y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    split <;> simp
  rw [hs]
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc _ _ y, inv_mul_cancel₀ hn]
  ring

/-- The identity applies to every real output, including signed estimates.
The independent digits outside the sampled set have been averaged out. -/
theorem uniform_seed (hit : D) {xs : List A} (hn : xs.Nodup) (f : Finset A → ℝ) :
    (Fintype.card (A → D) : ℝ)⁻¹ * (∑ s, f (draw hit s xs.toFinset)) =
      expect (Fintype.card D : ℝ)⁻¹ xs f := by
  haveI : Nonempty D := ⟨hit⟩
  induction xs generalizing f with
  | nil =>
    simp [draw, expect]
  | cons a ys ih =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp hn
    have ha' : a ∉ ys.toFinset := fun h => ha (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, refresh a (fun s => f (draw hit s (insert a ys.toFinset)))]
    simp only [draw_update _ _ _ ha', apply_ite f, one_digit]
    rw [expect, ← ih hy (fun R => f (insert a R)), ← ih hy f, sum_add_distrib,
      ← mul_sum, ← mul_sum]
    ring

end RangeParity.Mask
