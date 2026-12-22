import RangeParity.Branches
import RangeParity.MaskImplementation
import Mathlib.Tactic.Positivity

/-! The generating function calculation uses a single public mask and pays
for all terms together. No independence between guessed paths is assumed. -/
noncomputable section
namespace RangeParity.Verification
open RangeParity.Mask RangeParity.MaskImplementation

variable {A V I : Type*} [DecidableEq A]

lemma scale_expect (p : ℝ) (xs : List A) (b : ℝ) (f : Finset A → ℝ) :
    expect p xs (fun R => b * f R) = b * expect p xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a ys ih =>
    rw [expect, expect, ih (fun R => f (insert a R)), ih f]
    ring

lemma mask_mgf (p : ℝ) {xs : List A} (hn : xs.Nodup) :
    expect p xs (fun R => (2:ℝ)^R.card) = (1+p)^xs.length := by
  induction xs with
  | nil => simp [expect]
  | cons a ys ih =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp hn
    have hx : expect p ys (fun R => (2:ℝ)^(insert a R : Finset A).card) =
        expect p ys (fun R => 2 * (2:ℝ)^R.card) := by
      apply expect_congr
      intro R hR
      have hu : a ∉ R := fun h => ha (List.mem_toFinset.mp (hR h))
      rw [Finset.card_insert_of_not_mem hu, pow_succ, mul_comm]
    rw [expect, hx, scale_expect p ys 2 (fun R => (2:ℝ)^R.card), ih hy, List.length_cons,
      pow_succ]
    ring

theorem overflow_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {xs : List A} (hn : xs.Nodup) (cap : ℕ) :
    expect p xs (overflow cap) ≤ (1+p)^xs.length / 2^(cap+1) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^(cap+1)), mul_comm, ← scale_expect, ← mask_mgf p hn]
  apply expect_mono hp hp'
  intro R
  unfold overflow
  split
  · rename_i h
    rw [mul_one]
    exact pow_le_pow_right₀ (by norm_num) h
  · rw [mul_zero]
    positivity

/-- Each filter term is an adaptive request plan. The expansion identity
and the scalar approximation bound are explicit hypotheses. -/
theorem signed_mask_error {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (xs : List A) (hn : xs.Nodup) (mem : A → Option V)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (D budget : ℕ) (L ε : ℝ) (hL : 0 ≤ L)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L)
    (t : Branches.Tree) (N J : ℕ) (P : ℕ → ℝ)
    (hN : t.depth ≤ N) (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded) (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (Nat.choose ((i+1)+J+1) J : ℝ) * |P (i+1)| ≤ ε)
    (hexpand : (∑ i ∈ terms, coeff i * value ((plans i).run mem)) = t.eval J P) :
    |expect p xs (capped budget (decoder p mem terms coeff plans)) - t.ideal| ≤
       L / p ^ D * ((1+p)^xs.length / 2^(budget+1)) + ε := by
  have he := Branches.filter_correct t N J P ε hN hJ hb hP hε
  rw [← hexpand] at he
  refine (capped_decoder_bound hp hp' hn hs terms coeff plans D budget L ε t.ideal
    ht hv hc he).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (overflow_bound hp.le hp' hn budget)
      (by positivity)) _
end RangeParity.Verification

