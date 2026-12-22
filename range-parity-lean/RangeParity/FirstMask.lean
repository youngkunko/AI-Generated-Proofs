import RangeParity.Overlay
import RangeParity.Verification
import RangeParity.Experiment

/-!
# Preservation under the first independent mask

The source law first draws a finite history, then a query and an independent
mask. A row of the target experiment can depend on the history and the mask,
but the row map receives no query. The two scalar identities specify the
masses in these coordinates. The error estimates are derived from replay.
-/

noncomputable section
namespace RangeParity.FirstMask
open Finset

variable {A Q : Type} [DecidableEq A]

theorem expect_add (p : ℝ) (xs : List A) (f g : Finset A → ℝ) :
    Mask.expect p xs (fun R => f R + g R) = Mask.expect p xs f + Mask.expect p xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons a ys ih =>
    rw [Mask.expect, Mask.expect, Mask.expect,
      ih (fun R => f (insert a R)) (fun R => g (insert a R)), ih f g]
    ring

/-- The test need only hold on sets actually supported by the sample. -/
theorem expect_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (f g : Finset A → ℝ) (h : ∀ R, R ⊆ xs.toFinset → f R ≤ g R) :
    Mask.expect p xs f ≤ Mask.expect p xs g := by
  let f' := fun R => if R ⊆ xs.toFinset then f R else g R
  have he : Mask.expect p xs f = Mask.expect p xs f' := by
    apply Mask.expect_congr
    intro R hR
    simp [f', hR]
  rw [he]
  apply Mask.expect_mono hp hp'
  intro R
  by_cases ht : R ⊆ xs.toFinset
  · simpa [f', ht] using h R ht
  · simp [f', ht]

/-- Integrate a pointwise success guarantee, paying for the two replay errors and the hard cap
on the very same mask. There is no independence requirement between them. -/
theorem compare_events {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (xs : List A) (qs : Finset Q) (μ : Q → ℝ) (hμ : ∀ q ∈ qs, 0 ≤ μ q)
    (good : Q → Bool) (success err test : Q → Finset A → Bool) (cap : ℕ)
    (h : ∀ q ∈ qs, ∀ S, S ⊆ xs.toFinset → good q = true →
      err q S = false → test q S = false → S.card ≤ cap → success q S = true) :
    (∑ q ∈ qs, μ q * (if good q then 1 else 0)) ≤
      Mask.eventProb p xs qs μ success + (Mask.eventProb p xs qs μ err +
        Mask.eventProb p xs qs μ test +
        Mask.eventProb p xs qs μ (fun _ S => decide (cap < S.card))) := by
  unfold Mask.eventProb
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [← mul_add, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ q hq)
  rw [← expect_add, ← expect_add, ← expect_add]
  refine le_trans (Mask.expect_const p xs (if good q then 1 else 0)).symm.le ?_
  apply expect_le hp hp'
  intro S hS
  have hc := h q hq S hS
  by_cases ho : cap < S.card <;>
    cases hg : good q <;> cases he : err q S <;> cases ht : test q S <;>
    cases hs : success q S <;> norm_num [hg,he,ht,hs,ho, Nat.le_of_not_lt] at hc ⊢

variable {k : ℕ} {b : Experiment k} {mass : ℝ} {c : ℕ}

/-- A concrete address and word type, with the queries of the target batch. -/
abbrev Source (b : Experiment k) (addresses words : ℕ) :=
  Overlay.Experiment (Fin addresses) (Fin words) Bool b.Q

/-- Realize the target success probability by a finite history distribution
and conditionally independent masks. The identities are definitions of the
two marginals in the source coordinates. The cap uses a numerical generating-function condition. -/
structure Coupling (b : Experiment k) (mass : ℝ) (c : ℕ) where
  histories : ℕ
  addresses : ℕ
  words : ℕ
  law : Fin histories → ℝ
  law_nonneg : ∀ i, 0 ≤ law i
  law_sum : (∑ i, law i) = 1
  source : Fin histories → Source b addresses words
  row : Fin histories → Finset (Option (Fin addresses)) → b.X
  good : Fin histories → b.Q → Bool
  p : ℝ
  s : ℝ
  U : ℝ
  hp : 0 < p
  hp' : p ≤ 1
  hs : 0 < s
  hU : 2 ≤ U
  cap : ℕ
  room : ∀ i, (1+p)^(source i).support.toList.length / 2^(cap+1) ≤ 1/400
  weights : ∀ i, ∀ q ∈ (source i).queries, 0 ≤ (source i).weight q
  normalized : ∀ i, (∑ q ∈ (source i).queries, (source i).weight q) = 1
  changes : ∀ i a, (source i).memory a ≠ (source i).fallback a → a ∈ (source i).changes
  size : ∀ i, ((source i).changes.card : ℝ) ≤ s * U^4
  time : ∀ i, ((source i).depth : ℝ) ≤ U^2
  budget : ∀ i, ∀ q ∈ (source i).queries, good i q = true →
    ∀ j < (source i).depth, ((source i).prefixSet j q).card ≤ c
  mass_eq : mass = ∑ i, law i * ∑ q ∈ (source i).queries,
    (source i).weight q * (if good i q then 1 else 0)
  rate_eq : b.rate = ∑ i, law i *
    Mask.eventProb p (source i).support.toList (source i).queries (source i).weight
      (fun q S => b.success (row i S) q)
  faithful : ∀ i, ∀ q ∈ (source i).queries, ∀ S, S ⊆ (source i).support →
    good i q = true →
    let τ := p^c / (s * U^16)
    let L := τ * p^c / U^16
    (source i).actual q = (source i).simulated τ q S →
    (source i).unlikelyTest c τ L q S = false →
    S.card ≤ cap → b.success (row i S) q = true

namespace Coupling

theorem error_budget (U : ℝ) (hU : 2 ≤ U) :
    1 / U^10 + 1 / U^14 ≤ 1/400 := by
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^10)
    (pow_le_pow_left₀ (by norm_num) hU 10)
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^14)
    (pow_le_pow_left₀ (by norm_num) hU 14)
  exact le_trans (add_le_add h₁ h₂) (by norm_num)

private theorem false_decision {P : Prop} {d : Decidable P} (h : @decide P d = false) : ¬ P :=
  @of_decide_eq_false P d h

theorem single (z : Coupling b mass c) (i : Fin z.histories) :
    (∑ q ∈ (z.source i).queries, (z.source i).weight q * (if z.good i q then 1 else 0)) ≤
    Mask.eventProb z.p (z.source i).support.toList (z.source i).queries (z.source i).weight
      (fun q S => b.success (z.row i S) q) + 1/200 := by
  let E := z.source i
  let τ := z.p^c / (z.s*z.U^16)
  let L := τ*z.p^c/z.U^16
  have hb := E.replay_bounds z.hp z.hp' (z.weights i) (z.normalized i).le (z.changes i)
    z.hs (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) z.hU) (z.size i) (z.time i) c
  refine le_trans (compare_events z.hp.le z.hp' E.support.toList E.queries E.weight
    (z.weights i) (z.good i) (fun q S => b.success (z.row i S) q)
    (E.discrepancy c τ) (E.unlikelyTest c τ L) z.cap ?_) ?_
  · intro q hq S hS hg he ht
    rw [Finset.toList_toFinset] at hS
    have hagree : E.actual q = E.simulated τ q S := by
      by_contra hne
      unfold Overlay.Experiment.discrepancy at he
      exact (false_decision he) ⟨hne, fun j hj _ => z.budget i q hq hg j hj⟩
    exact z.faithful i q hq S hS hg hagree ht
  · have hov : Mask.eventProb z.p E.support.toList E.queries E.weight
        (fun _ S => decide (z.cap < S.card)) ≤ 1/400 := by
      unfold Mask.eventProb
      simp only [decide_eq_true_eq, ← Finset.sum_mul, show (∑ q ∈ E.queries, E.weight q) = 1
        from z.normalized i, one_mul]
      exact (Verification.overflow_bound z.hp.le z.hp' E.support.nodup_toList z.cap).trans
        (z.room i)
    apply add_le_add le_rfl
    exact (add_le_add ((add_le_add hb.1 hb.2).trans (error_budget z.U z.hU)) hov).trans
      (by norm_num)

theorem preserve (z : Coupling b mass c) : mass ≤ b.rate + 1/200 := by
  rw [z.mass_eq, z.rate_eq]
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (single z i) (z.law_nonneg i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, z.law_sum, one_mul] at h
  exact h

end Coupling
end RangeParity.FirstMask
