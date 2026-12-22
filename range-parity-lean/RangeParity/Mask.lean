import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Independent samples and the two local overlay bounds

The universe is a duplicate-free address list.  Each entry is sampled independently.
The prefix set may depend on the query, but must be fixed before the sample.
All bounds below are multiplied by the appropriate power of the sampling probability.
-/

noncomputable section
namespace RangeParity.Mask

variable {A : Type*} [DecidableEq A] {p : ℝ} {xs : List A}

/-- Integrate a test function against the independent inclusion mask. -/
def expect (p : ℝ) : List A → (Finset A → ℝ) → ℝ
  | [], f => f ∅
  | a :: ys, f => p * expect p ys (fun R => f (insert a R)) + (1 - p) * expect p ys f

theorem expect_const (p : ℝ) (xs : List A) (x : ℝ) :
    expect p xs (fun _ => x) = x := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
    simp only [expect, ih]
    ring

theorem expect_congr {f g : Finset A → ℝ}
    (h : ∀ R, R ⊆ xs.toFinset → f R = g R) : expect p xs f = expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h ∅ (Finset.empty_subset _)
  | cons a ys ih =>
    rw [expect, expect]
    have h₁ : ∀ R : Finset A, R ⊆ ys.toFinset → f (insert a R) = g (insert a R) := by
      intro R hR
      apply h
      rw [List.toFinset_cons]
      exact Finset.insert_subset_insert a hR
    have h₂ : ∀ R, R ⊆ ys.toFinset → f R = g R := by
      intro R hR
      apply h
      rw [List.toFinset_cons]
      exact hR.trans (Finset.subset_insert _ _)
    rw [ih (f := fun R => f (insert a R)) (g := fun R => g (insert a R)) h₁, ih h₂]

theorem expect_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset A → ℝ}
    (h : ∀ R, f R ≤ g R) : expect p xs f ≤ expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h ∅
  | cons a ys ih =>
    rw [expect, expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun R => h (insert a R))) hp)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))

theorem expect_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) {f : Finset A → ℝ}
    (h : ∀ R, 0 ≤ f R) : 0 ≤ expect p xs f := by
  simpa only [expect_const] using
    (expect_mono (xs := xs) (f := fun _ => 0) (g := f) hp hp' h)

/-- Forcing a fixed set into the mask gives exactly the law of covering it,
with the normalizing factor kept on the left. -/
theorem force_eq (p : ℝ) (hn : xs.Nodup) (P : Finset A) (hP : P ⊆ xs.toFinset)
    (f : Finset A → ℝ) :
    p ^ P.card * expect p xs (fun R => f (R ∪ P)) =
      expect p xs (fun R => if P ⊆ R then f R else 0) := by
  induction xs generalizing P f with
  | nil =>
    have h : P = ∅ := Finset.subset_empty.mp (by simpa using hP)
    simp [h, expect]
  | cons a ys ih =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons] at hP
    rw [expect, expect]
    by_cases haP : a ∈ P
    · have htail : expect p ys (fun R => if P ⊆ R then f R else 0) = 0 := by
        refine Eq.trans ?_ (expect_const p ys (0 : ℝ))
        apply expect_congr
        intro R hR
        exact if_neg fun (h : P ⊆ R) => ha (List.mem_toFinset.mp (hR (h haP)))
      have hstep := ih hy (P.erase a) (Finset.subset_insert_iff.mp hP)
        (fun R => f (insert a R))
      simp only [← Finset.union_insert, Finset.insert_erase haP] at hstep
      have hsame (R : Finset A) : insert a R ∪ P = R ∪ P := by
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right R haP)]
      simp only [hsame, Finset.subset_insert_iff, htail, mul_zero, add_zero]
      rw [← hstep, ← Finset.card_erase_add_one haP, pow_succ]
      ring
    · have hyP : P ⊆ ys.toFinset := (Finset.subset_insert_iff_of_not_mem haP).mp hP
      have hstep := ih hy P hyP (fun R => f (insert a R))
      simp only [Finset.insert_union, Finset.subset_insert_iff_of_not_mem haP]
      rw [← hstep, ← ih hy P hyP f]
      ring

theorem force_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    {P : Finset A} (hP : P ⊆ xs.toFinset) {c : ℕ} (hc : P.card ≤ c)
    {f : Finset A → ℝ} (hf : ∀ R, 0 ≤ f R) :
    p ^ c * expect p xs (fun R => f (R ∪ P)) ≤ expect p xs f := by
  calc
    _ ≤ p ^ P.card * expect p xs (fun R => f (R ∪ P)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' hc)
        (expect_nonneg hp hp' (fun R => hf (R ∪ P)))
    _ = _ := force_eq p hn P hP f
    _ ≤ _ := by
      apply expect_mono hp hp'
      intro R
      split
      · exact le_rfl
      · exact hf R

variable {Q : Type*} {qs : Finset Q} {μ : Q → ℝ}

theorem expect_weighted_sum (p : ℝ) (xs : List A) (qs : Finset Q) (μ : Q → ℝ)
    (g : Finset A → Q → ℝ) :
    (∑ q ∈ qs, μ q * expect p xs (fun R => g R q)) =
      expect p xs (fun R => ∑ q ∈ qs, μ q * g R q) := by
  induction xs generalizing g with
  | nil => rfl
  | cons a ys ih =>
    simp only [expect]
    rw [← ih (fun R q => g (insert a R) q), ← ih g, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring

/-- Probability of an event on a query and an independent mask. -/
def eventProb (p : ℝ) (xs : List A) (qs : Finset Q) (μ : Q → ℝ)
    (bad : Q → Finset A → Bool) : ℝ :=
  ∑ q ∈ qs, μ q * expect p xs (fun R => if bad q R then 1 else 0)

/-- The change of measure applies separately to each query, before
dropping the restriction to correct prefixes. -/
theorem event_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    (bad : Q → Finset A → Bool) (g : Finset A → Q → ℝ)
    (hg : ∀ R q, 0 ≤ g R q) (hbad : ∀ q ∈ qs, ∀ R, bad q R = true → 1 ≤ g (R ∪ P q) q)
    {B : ℝ} (hB : ∀ R, (∑ q ∈ qs, μ q * g R q) ≤ B) :
    p ^ c * eventProb p xs qs μ bad ≤ B := by
  unfold eventProb
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ qs, μ q * expect p xs (fun R => g R q) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hμ q hq)
      refine le_trans ?_ (force_le hp hp' hn (hP q hq) (hc q hq)
        (f := fun S => g S q) (fun S => hg S q))
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp c)
      apply expect_mono hp hp'
      intro R
      split
      · exact hbad q hq R (by assumption)
      · exact hg _ _
    _ ≤ B := by
      rw [expect_weighted_sum]
      exact le_trans (expect_mono hp hp' (g := fun _ => B) hB)
        (expect_const p xs B).le

/-- Mass of a single address under a query distribution. -/
def freq (qs : Finset Q) (μ : Q → ℝ) (visit : Q → A) (a : A) : ℝ :=
  ∑ q ∈ qs, if visit q = a then μ q else 0

theorem freq_nonneg (hμ : ∀ q ∈ qs, 0 ≤ μ q) (visit : Q → A) (a : A) :
    0 ≤ freq qs μ visit a := by
  apply Finset.sum_nonneg
  intro q hq
  split
  · exact hμ q hq
  · exact le_rfl

theorem freq_on_set (qs : Finset Q) (μ : Q → ℝ) (visit : Q → A) (S : Finset A) :
    (∑ q ∈ qs, μ q * (if visit q ∈ S then 1 else 0)) =
      ∑ a ∈ S, freq qs μ visit a := by
  unfold freq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_ite_eq]
  split <;> simp

theorem freq_total_le (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (visit : Q → A) (S : Finset A) : (∑ a ∈ S, freq qs μ visit a) ≤ 1 := by
  rw [← freq_on_set]
  refine le_trans ?_ hμsum
  apply Finset.sum_le_sum
  intro q hq
  split
  · exact (mul_one _).le
  · simpa using hμ q hq

/-- A wrong omitted change on a correct prefix must be reproduced as a
low-frequency changed request on the forced overlay. The prefix may depend
on the query; no assumption is needed on the length of a wrong continuation. -/
theorem first_omission (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    (C : Finset A) {τ : ℝ} (hτ : 0 ≤ τ)
    (sim : Finset A → Q → A) (bad : Q → Finset A → Bool)
    (hbad : ∀ q ∈ qs, ∀ R, bad q R = true →
      sim (R ∪ P q) q ∈ C ∧ freq qs μ (sim (R ∪ P q)) (sim (R ∪ P q) q) < τ) :
    p ^ c * eventProb p xs qs μ bad ≤ (C.card : ℝ) * τ := by
  let S := fun R => C.filter (fun a => freq qs μ (sim R) a < τ)
  refine event_le hp hp' hn hμ P hP hc bad
    (fun R q => if sim R q ∈ S R then 1 else 0) ?_ ?_ ?_
  · intro R q
    dsimp only
    split <;> simp
  · intro q hq R he
    have hm : sim (R ∪ P q) q ∈ S (R ∪ P q) := Finset.mem_filter.mpr (hbad q hq R he)
    dsimp only
    rw [if_pos hm]
  · intro R
    rw [freq_on_set]
    calc
      _ ≤ ∑ _a ∈ S R, τ := by
        apply Finset.sum_le_sum
        intro a ha
        exact (Finset.mem_filter.mp ha).2.le
      _ ≤ (C.card : ℝ) * τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (Finset.card_le_card (Finset.filter_subset _ C))) hτ

/-- A test on an address with low true frequency requires high simulated
frequency. The address used here is always the *true* request. -/
theorem low_test (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    {τ L : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L)
    (real : Q → A) (sim : Finset A → Q → A) (bad : Q → Finset A → Bool)
    (hbad : ∀ q ∈ qs, ∀ R, bad q R = true →
      freq qs μ real (real q) < L ∧ τ ≤ freq qs μ (sim (R ∪ P q)) (real q)) :
    p ^ c * eventProb p xs qs μ bad * τ ≤ L := by
  let S := fun R => (qs.image real).filter
    (fun a => freq qs μ real a < L ∧ τ ≤ freq qs μ (sim R) a)
  apply (le_div_iff₀ hτ).mp
  refine event_le hp hp' hn hμ P hP hc bad
    (fun R q => if real q ∈ S R then 1 else 0) ?_ ?_ ?_
  · intro R q
    dsimp only
    split <;> simp
  · intro q hq R he
    have hm : real q ∈ S (R ∪ P q) := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem real hq, hbad q hq R he⟩
    dsimp only
    rw [if_pos hm]
  · intro R
    rw [freq_on_set, le_div_iff₀ hτ, Finset.sum_mul]
    calc
      _ ≤ ∑ a ∈ S R, L * freq qs μ (sim R) a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ha).2
        exact mul_le_mul h₁.le h₂ hτ.le hL
      _ ≤ L := by
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (freq_total_le hμ hμsum (sim R) (S R)) hL

variable {I : Type*}

/-- Union bound with all slot events evaluated on the same mask.
In particular no independence between successive slots is used. -/
theorem slot_union (hp : 0 ≤ p) (hp' : p ≤ 1) (hμ : ∀ q ∈ qs, 0 ≤ μ q)
    (J : Finset I) (bad : Q → Finset A → Bool) (slot : I → Q → Finset A → Bool)
    (cover : ∀ q ∈ qs, ∀ R, bad q R = true → ∃ j ∈ J, slot j q R = true)
    {B : ℝ} (bound : ∀ j ∈ J, eventProb p xs qs μ (slot j) ≤ B) :
    eventProb p xs qs μ bad ≤ (J.card : ℝ) * B := by
  calc
    _ ≤ ∑ j ∈ J, eventProb p xs qs μ (slot j) := by
      unfold eventProb
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro q hq
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hμ q hq)
      have he := expect_weighted_sum p xs J (fun _ => 1)
        (fun R j => if slot j q R then 1 else 0)
      simp only [one_mul] at he
      rw [he]
      apply expect_mono hp hp'
      intro R
      have hnonneg (j : I) (_ : j ∈ J) :
          (0 : ℝ) ≤ if slot j q R then 1 else 0 := by split <;> simp
      split
      next ht =>
        obtain ⟨j, hj, hv⟩ := cover q hq R ht
        simpa only [hv, if_true] using Finset.single_le_sum hnonneg hj
      next => exact Finset.sum_nonneg hnonneg
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum bound

/-- Slotwise omission and low-test bounds with the parameters of the
time-tail argument. Every query uses one mask shared across all slots.
If a prefix exceeds the cap, the slot event can be set to false there
and its forced set replaced by the empty set. -/
theorem overlay_errors (hp : 0 < p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (J : Finset I) (C : Finset A) (P : I → Q → Finset A) {c : ℕ}
    (hP : ∀ j ∈ J, ∀ q ∈ qs, P j q ⊆ xs.toFinset)
    (hc : ∀ j ∈ J, ∀ q ∈ qs, (P j q).card ≤ c)
    {s U : ℝ} (hs : 0 < s) (hU : 0 < U)
    (hC : (C.card : ℝ) ≤ s * U ^ 4) (hT : (J.card : ℝ) ≤ U ^ 2)
    (real : I → Q → A) (sim : I → Finset A → Q → A)
    (miss test : I → Q → Finset A → Bool)
    (someMiss someTest : Q → Finset A → Bool)
    (coverM : ∀ q ∈ qs, ∀ R, someMiss q R = true → ∃ j ∈ J, miss j q R = true)
    (coverT : ∀ q ∈ qs, ∀ R, someTest q R = true → ∃ j ∈ J, test j q R = true)
    (hmiss : ∀ j ∈ J, ∀ q ∈ qs, ∀ R, miss j q R = true →
      sim j (R ∪ P j q) q ∈ C ∧
      freq qs μ (sim j (R ∪ P j q)) (sim j (R ∪ P j q) q) < p^c / (s * U^16))
    (htest : ∀ j ∈ J, ∀ q ∈ qs, ∀ R, test j q R = true →
      freq qs μ (real j) (real j q) < p^c / (s * U^16) * p^c / U^16 ∧
      p^c / (s * U^16) ≤ freq qs μ (sim j (R ∪ P j q)) (real j q)) :
    eventProb p xs qs μ someMiss ≤ 1 / U^10 ∧
    eventProb p xs qs μ someTest ≤ 1 / U^14 := by
  have hpc : 0 < p^c := pow_pos hp _
  have hτ : 0 < p^c / (s * U^16) := div_pos hpc (mul_pos hs (pow_pos hU _))
  have hL : 0 < p^c / (s * U^16) * p^c / U^16 :=
    div_pos (mul_pos hτ hpc) (pow_pos hU _)
  constructor
  · refine le_trans (slot_union hp.le hp' hμ J someMiss miss coverM (B := 1 / U^12) ?_) ?_
    · intro j hj
      have he := first_omission hp.le hp' hn hμ (P j) (hP j hj) (hc j hj)
        C hτ.le (sim j) (miss j) (hmiss j hj)
      apply le_of_mul_le_mul_left _ hpc
      refine le_trans he ?_
      calc
        _ ≤ s * U^4 * (p^c / (s * U^16)) := mul_le_mul_of_nonneg_right hC hτ.le
        _ = p^c * (1 / U^12) := by field_simp; ring
    · calc
        _ ≤ U^2 * (1 / U^12) := mul_le_mul_of_nonneg_right hT
          (div_nonneg zero_le_one (pow_pos hU _).le)
        _ = 1 / U^10 := by field_simp; ring
  · refine le_trans (slot_union hp.le hp' hμ J someTest test coverT (B := 1 / U^16) ?_) ?_
    · intro j hj
      have he := low_test hp.le hp' hn hμ hμsum (P j) (hP j hj) (hc j hj)
        hτ hL.le (real j) (sim j) (test j) (htest j hj)
      apply le_of_mul_le_mul_left _ hpc
      apply le_of_mul_le_mul_right _ hτ
      refine le_trans he ?_
      exact le_of_eq (by ring)
    · calc
        _ ≤ U^2 * (1 / U^16) := mul_le_mul_of_nonneg_right hT
          (div_nonneg zero_le_one (pow_pos hU _).le)
        _ = 1 / U^14 := by field_simp; ring

end RangeParity.Mask
