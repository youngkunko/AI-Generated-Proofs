import RangeParity.Mask

/-!
# Exact inversion of the final verification mask

The hypothetical full-memory execution of a term fixes its value and the
set of addresses required by that term. An adaptive requirement may depend
on earlier supplied words. The plan cannot make unrelated decisions by
looking at the final mask. Requests for absent words reject the term.

The same mask is reused for every term. Inverting the coverage probability
of a *set* charges a repeated request only once. We allow arbitrary signed
coefficients. Nothing in the proof requires independence between terms.
-/

noncomputable section
namespace RangeParity.MaskImplementation

open RangeParity.Mask

variable {A V I : Type*} [DecidableEq A]

/-- A lookup either supplies the requested changed word or rejects the term.
A monomial check can ignore the returned word in its continuation. -/
inductive Plan (A V : Type*) where
  | reject
  | finish (value : ℝ)
  | request (address : A) (next : V → Plan A V)

/-- Add a required address to a successful result. -/
def charge (a : A) : Option (ℝ × Finset A) → Option (ℝ × Finset A)
  | none => none
  | some (v, s) => some (v, insert a s)

/-- Only sampled entries of the dictionary are visible to the decoder. -/
def restrict (mem : A → Option V) (R : Finset A) (a : A) : Option V :=
  if a ∈ R then mem a else none

def Plan.run (mem : A → Option V) : Plan A V → Option (ℝ × Finset A)
  | .reject => none
  | .finish v => some (v, ∅)
  | .request a k =>
    match mem a with
    | none => none
    | some w => charge a ((k w).run mem)

def keep (R : Finset A) : Option (ℝ × Finset A) → Option (ℝ × Finset A)
  | none => none
  | some (v, s) => if s ⊆ R then some (v, s) else none

/-- No missing request redirects the branch. A masked execution either
produces the same value and support as the full execution or rejects. -/
theorem run_mask (t : Plan A V) (mem : A → Option V) (R : Finset A) :
    t.run (restrict mem R) = keep R (t.run mem) := by
  induction t with
  | reject => rfl
  | finish v => simp [Plan.run, keep, Finset.empty_subset]
  | request a k ih =>
    by_cases ha : a ∈ R
    · cases hv : mem a with
      | none => simp [Plan.run, restrict, ha, hv, keep]
      | some w =>
        have hr : restrict mem R a = some w := by simp [restrict, ha, hv]
        simp only [Plan.run, hr, hv, ih]
        cases he : (k w).run mem with
        | none => rfl
        | some y =>
          obtain ⟨v,s⟩ := y
          by_cases hs : s ⊆ R <;> simp [charge, keep, Finset.insert_subset_iff, ha, hs]
    · have hr : restrict mem R a = none := if_neg ha
      cases hv : mem a with
      | none => simp [Plan.run, hr, hv, keep]
      | some w =>
        simp only [Plan.run, hr, hv]
        cases he : (k w).run mem with
        | none => rfl
        | some y =>
          obtain ⟨v,s⟩ := y
          simp [charge, keep, Finset.insert_subset_iff, ha]

def value (x : Option (ℝ × Finset A)) : ℝ :=
  (x.map Prod.fst).getD 0

def need (x : Option (ℝ × Finset A)) : Finset A :=
  (x.map Prod.snd).getD ∅

/-- Divide by the coverage probability of the distinct keys on success. -/
def invert (p : ℝ) (x : Option (ℝ × Finset A)) : ℝ :=
  value x / p ^ (need x).card

def term (p : ℝ) (t : Plan A V) (mem : A → Option V) (R : Finset A) : ℝ :=
  invert p (t.run (restrict mem R))

theorem term_eq (p : ℝ) (t : Plan A V) (mem : A → Option V) (R : Finset A) :
    term p t mem R = if need (t.run mem) ⊆ R then invert p (t.run mem) else 0 := by
  rw [term, run_mask]
  cases ht : t.run mem with
  | none => simp [keep, need, invert, value]
  | some y =>
    obtain ⟨v,s⟩ := y
    by_cases hs : s ⊆ R <;> simp [keep, need, invert, value, hs]

theorem run_subset (t : Plan A V) (mem : A → Option V) (S : Finset A)
    (hs : ∀ a, mem a ≠ none → a ∈ S) : need (t.run mem) ⊆ S := by
  induction t with
  | reject => exact Finset.empty_subset _
  | finish v => exact Finset.empty_subset _
  | request a k ih =>
    cases hv : mem a with
    | none => simp [Plan.run, hv, need]
    | some w =>
      have ha := hs a (by simp [hv])
      have ht := ih w
      simp only [Plan.run, hv]
      cases he : (k w).run mem with
      | none => exact Finset.empty_subset _
      | some y =>
        obtain ⟨v,s⟩ := y
        rw [he] at ht
        exact Finset.insert_subset_iff.mpr ⟨ha, ht⟩

variable {p : ℝ} {xs : List A} {mem : A → Option V}

/-- Unbiasedness holds for a fixed underlying memory and execution plan. -/
theorem expect_term (hp : 0 < p) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset) (t : Plan A V) :
    expect p xs (term p t mem) = value (t.run mem) := by
  calc
    _ = expect p xs (fun R => if need (t.run mem) ⊆ R then invert p (t.run mem) else 0) :=
      expect_congr (fun R _ => term_eq p t mem R)
    _ = p ^ (need (t.run mem)).card * expect p xs (fun _ => invert p (t.run mem)) :=
      (force_eq p hn _ (run_subset t mem _ hs) (fun _ => invert p (t.run mem))).symm
    _ = _ := by
      rw [expect_const, invert, mul_comm, div_mul_cancel₀ _ (pow_pos hp _).ne']

/-- The index can contain both a guessed branch and a monomial. -/
def decoder (p : ℝ) (mem : A → Option V) (terms : Finset I)
    (coeff : I → ℝ) (plans : I → Plan A V) (R : Finset A) : ℝ :=
  ∑ i ∈ terms, coeff i * term p (plans i) mem R

theorem expect_decoder (hp : 0 < p) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V) :
    expect p xs (decoder p mem terms coeff plans) =
      ∑ i ∈ terms, coeff i * value ((plans i).run mem) := by
  unfold decoder
  rw [← expect_weighted_sum p xs terms coeff (fun R i => term p (plans i) mem R)]
  exact Finset.sum_congr rfl (fun i _ => congrArg (coeff i * ·) (expect_term hp hn hs (plans i)))

theorem abs_term_le (hp : 0 < p) (hp' : p ≤ 1)
    (t : Plan A V) (R : Finset A) (D : ℕ)
    (ht : (need (t.run mem)).card ≤ D)
    (hv : |value (t.run mem)| ≤ 1) : |term p t mem R| ≤ 1 / p ^ D := by
  rw [term_eq]
  split
  · rw [invert, abs_div, abs_of_pos (pow_pos hp _)]
    exact (div_le_div_of_nonneg_right hv (pow_pos hp _).le).trans
      (div_le_div_of_nonneg_left zero_le_one (pow_pos hp D)
        (pow_le_pow_of_le_one hp.le hp' ht))
  · rw [abs_zero]
    exact div_nonneg zero_le_one (pow_pos hp _).le

/-- A uniform bound, including on masks of very small probability. -/
theorem abs_decoder_le (hp : 0 < p) (hp' : p ≤ 1)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (R : Finset A) (D : ℕ) (L : ℝ)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L) :
    |decoder p mem terms coeff plans R| ≤ L / p ^ D := by
  calc
    _ ≤ ∑ i ∈ terms, |coeff i * term p (plans i) mem R| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ terms, |coeff i| * (1 / p ^ D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_term_le hp hp' (plans i) R D (ht i hi) (hv i hi)) (abs_nonneg _)
    _ ≤ L * (1 / p ^ D) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hc (div_nonneg zero_le_one (pow_pos hp _).le)
    _ = _ := by rw [← mul_div_assoc, mul_one]

variable {B M : Type*}

/-- With at most J positive guesses and monomial degree at most D, an
absolute coefficient sum at most L per branch gives the claimed amplitude.
There is no need for the two sets of required addresses to be disjoint. -/
theorem abs_decoder_le_of_blocks (hp : 0 < p) (hp' : p ≤ 1)
    (branches : Finset B) (monomials : Finset M) (coeff : B × M → ℝ)
    (plans : B × M → Plan A V) (R : Finset A) (J D : ℕ) (L : ℝ)
    (positives : B → Finset A) (checks : B × M → Finset A)
    (ht : ∀ b ∈ branches, ∀ m ∈ monomials,
      need ((plans (b,m)).run mem) ⊆ positives b ∪ checks (b,m))
    (hj : ∀ b ∈ branches, (positives b).card ≤ J)
    (hd : ∀ b ∈ branches, ∀ m ∈ monomials, (checks (b,m)).card ≤ D)
    (hv : ∀ b ∈ branches, ∀ m ∈ monomials, |value ((plans (b,m)).run mem)| ≤ 1)
    (hc : ∀ b ∈ branches, ∑ m ∈ monomials, |coeff (b,m)| ≤ L) :
    |decoder p mem (branches ×ˢ monomials) coeff plans R| ≤
      (branches.card : ℝ) * L / p ^ (J + D) := by
  apply abs_decoder_le hp hp' (branches ×ˢ monomials) coeff plans R (J+D)
    ((branches.card : ℝ) * L)
  · rintro ⟨b,m⟩ hb
    obtain ⟨hb,hm⟩ := Finset.mem_product.mp hb
    exact (Finset.card_le_card (ht b hb m hm)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hj b hb) (hd b hb m hm)))
  · rintro ⟨b,m⟩ hb
    obtain ⟨hb,hm⟩ := Finset.mem_product.mp hb
    exact hv b hb m hm
  · rw [Finset.sum_product]
    calc
      _ ≤ ∑ _ ∈ branches, L := Finset.sum_le_sum hc
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


/-- A hard cap for the number of dictionary entries supplied. -/
def capped (budget : ℕ) (D : Finset A → ℝ) (R : Finset A) : ℝ :=
  if budget < R.card then 0 else D R

def overflow (budget : ℕ) (R : Finset A) : ℝ :=
  if budget < R.card then 1 else 0

private theorem expect_gap (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (f g z : Finset A → ℝ) (F : ℝ) (h : ∀ R, f R - g R ≤ F * z R) :
    expect p xs f - expect p xs g ≤ F * expect p xs z := by
  induction xs generalizing f g z with
  | nil => exact h ∅
  | cons a ys ih =>
    rw [expect, expect, expect]
    calc
      _ = p * (expect p ys (fun R => f (insert a R)) - expect p ys (fun R => g (insert a R)))
         + (1-p) * (expect p ys f - expect p ys g) := by ring
      _ ≤ p * (F * expect p ys (fun R => z (insert a R))) + (1-p) * (F * expect p ys z) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (ih _ _ _ (fun R => h (insert a R))) hp)
          (mul_le_mul_of_nonneg_left (ih f g z h) (sub_nonneg.mpr hp'))
      _ = _ := by ring

theorem cap_error (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (budget : ℕ) (D : Finset A → ℝ) (F : ℝ) (hb : ∀ R, |D R| ≤ F) :
    |expect p xs (capped budget D) - expect p xs D| ≤
      F * expect p xs (overflow budget) := by
  apply abs_sub_le_iff.mpr
  constructor
  · apply expect_gap hp hp'
    intro R
    by_cases hr : budget < R.card
    · simpa [capped, overflow, hr] using (neg_le_abs (D R)).trans (hb R)
    · simp [capped, overflow, hr]
  · apply expect_gap hp hp'
    intro R
    by_cases hr : budget < R.card
    · simpa [capped, overflow, hr] using (le_abs_self (D R)).trans (hb R)
    · simp [capped, overflow, hr]

/-- Combine inversion, the supplied signed filter's pointwise error, and
the probability of exceeding the hard message cap. Here xs lists the
nonempty entries, so its sampled subset has size equal to the sent list. -/
theorem capped_decoder_bound (hp : 0 < p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (D budget : ℕ) (L ε target : ℝ)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L)
    (he : |(∑ i ∈ terms, coeff i * value ((plans i).run mem)) - target| ≤ ε) :
    |expect p xs (capped budget (decoder p mem terms coeff plans)) - target| ≤
      L / p ^ D * expect p xs (overflow budget) + ε := by
  let out := decoder p mem terms coeff plans
  apply le_trans (abs_sub_le _ (expect p xs out) _)
  apply add_le_add
  · exact cap_error hp.le hp' xs budget out (L / p ^ D)
      (fun R => abs_decoder_le hp hp' terms coeff plans R D L ht hv hc)
  · dsimp [out]
    rw [expect_decoder hp hn hs]
    exact he

end RangeParity.MaskImplementation
