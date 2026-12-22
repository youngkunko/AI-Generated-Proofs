import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Private edges and adaptive repeat counting

The ordered set of visits represents all layers of all batches in an
even-moment expansion. An edge label includes the layer. A repeat is
defined only using earlier unmarked visits. The count of all exceptions
uses an adaptive branching inequality, never independence of repeats.
All probability inequalities for a uniform finite experiment are written
with the denominators cleared.
-/

namespace RangeParity.Repeats

open Finset

section Visits

variable {V E : Type*} [LinearOrder V] [DecidableEq E]

/-- An unmarked visit whose edge has already occurred at an unmarked visit. -/
def repeats (visits marked : Finset V) (edge : V → E) : Finset V :=
  (visits \ marked).filter fun x =>
    ∃ y ∈ visits \ marked, y < x ∧ edge y = edge x

/-- The selected visit uses its edge exactly once, even counting all other visits. -/
def HasPrivate (visits selected : Finset V) (edge : V → E) : Prop :=
  ∃ x ∈ selected, ∀ y ∈ visits, edge y = edge x → y = x

theorem repeats_subset (visits marked : Finset V) (edge : V → E) :
    repeats visits marked edge ⊆ visits := by
  intro x hx
  exact (mem_sdiff.mp (mem_filter.mp hx).1).1

/-- After removing all marked visits and repeats there is at most one
remaining representative of each edge. -/
theorem survivors_injective (visits marked : Finset V) (edge : V → E) :
    Set.InjOn edge ↑(visits \ (marked ∪ repeats visits marked edge)) := by
  have notEarlier :
      ∀ x ∈ visits \ (marked ∪ repeats visits marked edge),
      ∀ y ∈ visits \ (marked ∪ repeats visits marked edge),
      edge y = edge x → ¬ y < x := by
    intro x hx y hy he hlt
    obtain ⟨hxv, hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hyv, hyb⟩ := mem_sdiff.mp hy
    have hxm : x ∉ marked := fun h => hxb (mem_union.mpr (.inl h))
    have hym : y ∉ marked := fun h => hyb (mem_union.mpr (.inl h))
    apply hxb
    apply mem_union.mpr
    right
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxv, hxm⟩, y, mem_sdiff.mpr ⟨hyv, hym⟩, hlt, he⟩
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt (notEarlier x hx y hy he.symm))
    (le_of_not_gt (notEarlier y hy x hx he))

/-- Charge one possible selected survivor plus one removed visit to each
marked visit or repeat. The sets of selected and marked visits may overlap. -/
theorem no_private_card (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits) (hn : ¬ HasPrivate visits selected edge) :
    selected.card ≤ 2 * (marked.card + (repeats visits marked edge).card) := by
  let bad := marked ∪ repeats visits marked edge
  have inj := survivors_injective visits marked edge
  have subset : selected \ bad ⊆ visits \ bad := by
    intro x hx
    exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have ht : (selected \ bad).card ≤ (bad.image edge).card := by
    apply card_le_card_of_injOn edge _ (inj.mono (show
      (↑(selected \ bad) : Set V) ⊆ ↑(visits \ bad) from subset))
    intro x hx
    by_contra hb
    apply hn
    refine ⟨x, (mem_sdiff.mp hx).1, ?_⟩
    intro y hy he
    have hyb : y ∉ bad := fun h => hb (mem_image.mpr ⟨y, h, he⟩)
    exact inj (mem_sdiff.mpr ⟨hy, hyb⟩) (subset hx) he
  have ht' : (selected \ bad).card ≤ bad.card := ht.trans card_image_le
  have h₁ : selected.card ≤ (selected \ bad).card + bad.card := card_le_card_sdiff_add_card
  have h₂ : bad.card ≤ marked.card + (repeats visits marked edge).card := card_union_le _ _
  omega

theorem private_of_few_repeats (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits)
    (hsize : 2 * (marked.card + (repeats visits marked edge).card) < selected.card) :
    HasPrivate visits selected edge := by
  by_contra hn
  exact (Nat.not_le_of_lt hsize) (no_private_card visits selected marked edge hs hn)

/-- Integer form of the constants in the butterfly moment comparison. -/
theorem private_of_regular (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits)
    (hsel : visits.card ≤ 1024 * selected.card)
    (hmark : 8192 * marked.card ≤ visits.card)
    (hrep : 4096 * (repeats visits marked edge).card < visits.card) :
    HasPrivate visits selected edge := by
  apply private_of_few_repeats visits selected marked edge hs
  omega

end Visits

section Exposure

variable {V Ω : Type*} [LinearOrder V]

/-- Outcomes at which all positions in a specified set are repeats. -/
def hits (space : Finset Ω) (bad : Ω → Finset V) (I : Finset V) : Finset Ω :=
  space.filter fun ω => I ⊆ bad ω

/-- Condition only on the specified earlier repeat events. It is permissible
for the set of bad digits to depend on the full earlier exposure. -/
def BranchBound (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den : ℕ) : Prop :=
  ∀ j ∈ visits, ∀ I ⊆ visits, (∀ i ∈ I, i < j) →
    (hits space bad (insert j I)).card * den ≤ (hits space bad I).card * num

/-- Multiplication of the conditional bounds in chronological order. -/
theorem prescribed_bound (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den : ℕ) (hb : BranchBound space visits bad num den)
    (I : Finset V) (hI : I ⊆ visits) :
    (hits space bad I).card * den ^ I.card ≤ space.card * num ^ I.card := by
  induction I using Finset.induction_on_max with
  | h0 => simp [hits]
  | step j I hlt ih =>
    have hj : j ∈ visits := hI (mem_insert_self _ _)
    have hs : I ⊆ visits := fun i hi => hI (mem_insert_of_mem hi)
    have hn : j ∉ I := fun h => (lt_irrefl j) (hlt j h)
    rw [card_insert_of_not_mem hn, pow_succ, pow_succ]
    calc
      _ = ((hits space bad (insert j I)).card * den) * den ^ I.card := by ac_rfl
      _ ≤ ((hits space bad I).card * num) * den ^ I.card :=
        Nat.mul_le_mul_right _ (hb j hj I hs hlt)
      _ = ((hits space bad I).card * den ^ I.card) * num := by ac_rfl
      _ ≤ (space.card * num ^ I.card) * num := Nat.mul_le_mul_right _ (ih hs)
      _ = _ := Nat.mul_assoc _ _ _

/-- Uniform finite union bound, with the binomial coefficient retained. -/
theorem adaptive_union_bound [DecidableEq Ω] (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den r : ℕ) (hb : BranchBound space visits bad num den)
    (hsub : ∀ ω ∈ space, bad ω ⊆ visits) :
    (space.filter fun ω => r ≤ (bad ω).card).card * den ^ r ≤
      visits.card.choose r * (space.card * num ^ r) := by
  let candidates := visits.powersetCard r
  have hs : (space.filter fun ω => r ≤ (bad ω).card) ⊆
      candidates.biUnion (hits space bad) := by
    intro ω hω
    obtain ⟨hm, hc⟩ := mem_filter.mp hω
    obtain ⟨I, hi, hcard⟩ := exists_subset_card_eq hc
    exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨hi.trans (hsub ω hm), hcard⟩,
      mem_filter.mpr ⟨hm, hi⟩⟩
  calc
    _ ≤ (∑ I ∈ candidates, (hits space bad I).card) * den ^ r :=
      Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ I ∈ candidates, (hits space bad I).card * den ^ r := sum_mul _ _ _
    _ ≤ ∑ _I ∈ candidates, space.card * num ^ r := by
      apply sum_le_sum
      intro I hi
      have hi' := mem_powersetCard.mp hi
      simpa only [hi'.2] using prescribed_bound space visits bad num den hb I hi'.1
    _ = _ := by simp [candidates]


variable [DecidableEq Ω]

/-- Exchange the current digit with a spare independent digit. An injective
exchange that leaves all earlier repeats intact and sends each repeat to
one of at most num possible spare digits gives the branching inequality.
The test for being regular is deliberately absent from these hypotheses. -/
theorem branch_of_exchange {D : Type*} [DecidableEq D]
    (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (digits : Finset D) (num : ℕ)
    (forbidden : V → Ω → Finset D)
    (swap : V → Ω × D → Ω × D)
    (hinj : ∀ j ∈ visits, Function.Injective (swap j))
    (hstay : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).1 ∈ space)
    (hprev : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits,
      ∀ i ∈ bad ω, i < j → i ∈ bad (swap j (ω,d)).1)
    (hforbid : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, j ∈ bad ω →
      (swap j (ω,d)).2 ∈ forbidden j (swap j (ω,d)).1)
    (hnum : ∀ j ∈ visits, ∀ ω ∈ space, (forbidden j ω).card ≤ num) :
    BranchBound space visits bad num digits.card := by
  intro j hj I _ hlt
  let S := hits space bad I
  let targets := fun ω => ({ω} : Finset Ω) ×ˢ forbidden j ω
  have hcard : ((hits space bad (insert j I)) ×ˢ digits).card ≤ (S.biUnion targets).card := by
    apply card_le_card_of_injOn (swap j) _ (hinj j hj).injOn
    rintro ⟨ω, d⟩ hp
    obtain ⟨hm, hd⟩ := mem_product.mp hp
    obtain ⟨hw, hall⟩ := mem_filter.mp hm
    have hx : (swap j (ω,d)).1 ∈ S := by
      apply mem_filter.mpr
      refine ⟨hstay j hj ω hw d hd, ?_⟩
      intro i hi
      exact hprev j hj ω hw d hd i (hall (mem_insert_of_mem hi)) (hlt i hi)
    apply mem_biUnion.mpr
    refine ⟨_, hx, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩
    exact hforbid j hj ω hw d hd (hall (mem_insert_self _ _))
  rw [card_product] at hcard
  calc
    _ ≤ ∑ ω ∈ S, (targets ω).card := hcard.trans card_biUnion_le
    _ ≤ ∑ _ω ∈ S, num := by
      apply sum_le_sum
      intro ω hω
      simpa [targets] using hnum j hj ω (mem_filter.mp hω).1
    _ = _ := by simp [S]

omit [LinearOrder V] in
theorem choose_le_powerset (visits : Finset V) (r : ℕ) :
    visits.card.choose r ≤ 2 ^ visits.card := by
  rw [← card_powersetCard r visits, ← card_powerset visits]
  exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1

/-- A ceiling threshold, so no divisibility hypothesis on the batch size is needed. -/
def cutoff (n : ℕ) : ℕ := (n + 4095) / 4096

/-- The entire exceptional set after cancellation is contained in the
large-repeat event on the *original* finite space. The parameters num,
den are the branching numerator and denominator, for instance A*v and B. -/
theorem exceptional_bound {E : Type*} [DecidableEq E]
    (space exceptional : Finset Ω) (visits : Finset V)
    (selected marked : Ω → Finset V) (edge : Ω → V → E) (num den : ℕ)
    (hb : BranchBound space visits (fun ω => repeats visits (marked ω) (edge ω)) num den)
    (hex : exceptional ⊆ space)
    (hs : ∀ ω ∈ exceptional, selected ω ⊆ visits)
    (hsel : ∀ ω ∈ exceptional, visits.card ≤ 1024 * (selected ω).card)
    (hmark : ∀ ω ∈ exceptional, 8192 * (marked ω).card ≤ visits.card)
    (hn : ∀ ω ∈ exceptional, ¬ HasPrivate visits (selected ω) (edge ω)) :
    exceptional.card * den ^ cutoff visits.card ≤
      2 ^ visits.card * (space.card * num ^ cutoff visits.card) := by
  let bad := fun ω => repeats visits (marked ω) (edge ω)
  have hsub : exceptional ⊆ space.filter (fun ω => cutoff visits.card ≤ (bad ω).card) := by
    intro ω hw
    refine mem_filter.mpr ⟨hex hw, ?_⟩
    have hrep : ¬ 4096 * (bad ω).card < visits.card := by
      intro h
      exact hn ω hw (private_of_regular visits (selected ω) (marked ω) (edge ω)
        (hs ω hw) (hsel ω hw) (hmark ω hw) h)
    unfold cutoff
    omega
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
    ((adaptive_union_bound space visits bad num den (cutoff visits.card) hb
      (fun _ _ => repeats_subset _ _ _)).trans
      (Nat.mul_le_mul_right _ (choose_le_powerset visits _)))

end Exposure

section Digits

variable {V Ω G D : Type*} [LinearOrder V] [DecidableEq Ω] [DecidableEq G] [DecidableEq D]

/-- Here the group name includes both the layer and the entering vertex. -/
def competitors (visits marked : Finset V) (group : V → G) (j : V) : Finset V :=
  (visits \ marked).filter fun i => i < j ∧ group i = group j

/-- A digit can create a repeat only by matching a previous unmarked visit
to the same group. An exchange is allowed to change *any* later quantities.
The bound on earlier competitors need only hold at unmarked visits. -/
theorem repeat_branch_of_digits
    (space : Finset Ω) (visits : Finset V) (marked : Ω → Finset V)
    (group : Ω → V → G) (digit : Ω → V → D) (digits : Finset D) (cap : ℕ)
    (swap : V → Ω × D → Ω × D)
    (hinj : ∀ j ∈ visits, Function.Injective (swap j))
    (hstay : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).1 ∈ space)
    (hspare : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).2 = digit ω j)
    (hmarks : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (swap j (ω,d)).1)
    (hgroups : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i ≤ j,
      group (swap j (ω,d)).1 i = group ω i)
    (hearlier : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i < j,
      digit (swap j (ω,d)).1 i = digit ω i)
    (hload : ∀ j ∈ visits, ∀ ω ∈ space, j ∉ marked ω →
      (competitors visits (marked ω) (group ω) j).card ≤ cap) :
    BranchBound space visits
      (fun ω => repeats visits (marked ω) (fun i => (group ω i, digit ω i)))
      cap digits.card := by
  let forbidden := fun j ω =>
    if j ∈ marked ω then (∅ : Finset D)
    else (competitors visits (marked ω) (group ω) j).image (digit ω)
  apply branch_of_exchange space visits _ digits cap forbidden swap hinj hstay
  · intro j hj ω hw d hd i hi hij
    obtain ⟨hu, k, hk, hki, he⟩ := mem_filter.mp hi
    obtain ⟨hiv, him⟩ := mem_sdiff.mp hu
    obtain ⟨hkv, hkm⟩ := mem_sdiff.mp hk
    have hkj := lt_trans hki hij
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hiv, hmarks j hj ω hw d hd i hij.le him⟩,
      k, mem_sdiff.mpr ⟨hkv, hmarks j hj ω hw d hd k hkj.le hkm⟩, hki, ?_⟩
    dsimp only
    rw [hgroups j hj ω hw d hd k hkj.le, hgroups j hj ω hw d hd i hij.le,
        hearlier j hj ω hw d hd k hkj, hearlier j hj ω hw d hd i hij]
    exact he
  · intro j hj ω hw d hd hrep
    obtain ⟨hu, i, hi, hij, he⟩ := mem_filter.mp hrep
    have hjm := hmarks j hj ω hw d hd j le_rfl (mem_sdiff.mp hu).2
    obtain ⟨hiv, him⟩ := mem_sdiff.mp hi
    obtain ⟨hg, hx⟩ := Prod.mk.inj he
    dsimp only [forbidden]
    rw [if_neg hjm]
    refine mem_image.mpr ⟨i, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hiv, hmarks j hj ω hw d hd i hij.le him⟩, hij, ?_⟩, ?_⟩
    · rw [hgroups j hj ω hw d hd i hij.le, hgroups j hj ω hw d hd j le_rfl, hg]
    · rw [hearlier j hj ω hw d hd i hij, hspare j hj ω hw d hd, hx]
  · intro j hj ω hw
    dsimp only [forbidden]
    split
    · simp
    · exact card_image_le.trans (hload j hj ω hw (by assumption))

/-- The simultaneous independent-digit experiment. Once sources are fixed,
assign a fresh digit to each visit. Groups and marks at i must be unchanged
by overwriting any digit at j ≥ i. Later visits can use that digit freely. -/
theorem uniform_digit_branch [Fintype V] [Fintype D]
    (marked : (V → D) → Finset V) (group : (V → D) → V → G) (cap : ℕ)
    (hmarks : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (Function.update ω j d))
    (hgroups : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      group (Function.update ω j d) i = group ω i)
    (hload : ∀ (ω : V → D) (j : V), j ∉ marked ω →
      (competitors univ (marked ω) (group ω) j).card ≤ cap) :
    BranchBound univ univ
      (fun ω => repeats univ (marked ω) (fun i => (group ω i, ω i)))
      cap (Fintype.card D) := by
  let swap := fun (j : V) (p : (V → D) × D) => (Function.update p.1 j p.2, p.1 j)
  have hinv : ∀ j, Function.Involutive (swap j) := by
    rintro j ⟨ω, d⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  apply repeat_branch_of_digits univ univ marked group (fun ω => ω) univ cap swap
  · exact fun j _ => (hinv j).injective
  · exact fun _ _ _ _ _ _ => mem_univ _
  · exact fun _ _ _ _ _ _ => rfl
  · exact fun j _ ω _ d _ i hi => hmarks ω j d i hi
  · exact fun j _ ω _ d _ i hi => hgroups ω j d i hi
  · exact fun _ _ _ _ _ _ _ hi => Function.update_of_ne hi.ne _ _
  · exact fun j _ ω _ => hload ω j

/-- The complete counting estimate for the exceptional regular expansions.
In the butterfly application card V = k*d*v, card D = B and cap = A*v.
The selected subset can even vary between outcomes. -/
theorem uniform_exceptional_bound [Fintype V] [Fintype D]
    (exceptional : Finset (V → D)) (selected marked : (V → D) → Finset V)
    (group : (V → D) → V → G) (cap : ℕ)
    (hmarks : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (Function.update ω j d))
    (hgroups : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      group (Function.update ω j d) i = group ω i)
    (hload : ∀ (ω : V → D) (j : V), j ∉ marked ω →
      (competitors univ (marked ω) (group ω) j).card ≤ cap)
    (hsel : ∀ ω ∈ exceptional, Fintype.card V ≤ 1024 * (selected ω).card)
    (hmark : ∀ ω ∈ exceptional, 8192 * (marked ω).card ≤ Fintype.card V)
    (hn : ∀ ω ∈ exceptional,
      ¬ HasPrivate univ (selected ω) (fun i => (group ω i, ω i))) :
    exceptional.card * (Fintype.card D) ^ cutoff (Fintype.card V) ≤
      2 ^ Fintype.card V * (Fintype.card (V → D) * cap ^ cutoff (Fintype.card V)) := by
  exact exceptional_bound univ exceptional univ selected marked
    (fun ω i => (group ω i, ω i)) cap (Fintype.card D)
    (uniform_digit_branch marked group cap hmarks hgroups hload)
    (subset_univ _) (fun _ _ => subset_univ _) hsel hmark hn

end Digits

end RangeParity.Repeats
