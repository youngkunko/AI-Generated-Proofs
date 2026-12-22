import RangeParity.Branches
import RangeParity.MaskImplementation

/-!
# Compiling occurrence guesses to shared-address verification plans

A public program chooses test addresses adaptively.  With the complete dictionary
it induces the analytical tree of feasible answers.  The compiler does not see
that dictionary.  It is parameterized by two sets of **occurrences**, while the
resulting plan requires a set of **addresses** and can reuse a word indefinitely.
-/
noncomputable section
namespace RangeParity.Compile
open MaskImplementation Branches Finset

variable {A V I B : Type} [DecidableEq A] [DecidableEq I]

/-- Public program between consecutive tests. A positive reply supplies the full
word. The negative continuation already incorporates the fallback word. -/
inductive Program (A V : Type) where
  | abort
  | leaf (v : ℝ)
  | test (a : A) (yes : V → Program A V) (no : Program A V)

namespace Program

/-- Analysis only. An absent address cannot give a positive reply. -/
def tree (mem : A → Option V) : Program A V → Tree
  | .abort => .abort
  | .leaf r => .leaf r
  | .test a yes no =>
    match mem a with
    | none => .forced (tree mem no)
    | some w => .split (tree mem (yes w)) (tree mem no)

/-- Requests at negative monomial positions check membership only. A positive
position consumes no monomial index, so an overlap will leave an unused index. -/
def plan : Program A V → List I → Finset I → Finset I → Plan A V
  | .abort, _, _, _ => .reject
  | .leaf r, _, g, m => if g = ∅ ∧ m = ∅ then .finish r else .reject
  | .test .., [], _, _ => .reject
  | .test a yes no, i :: is, g, m =>
    if i ∈ g then .request a (fun w => (yes w).plan is (g.erase i) m)
    else if i ∈ m then .request a (fun _ => no.plan is g (m.erase i))
    else no.plan is g m

private theorem val_charge (a : A) (o : Option (ℝ × Finset A)) :
    value (charge a o) = value o := by
  cases o <;> rfl

private theorem need_charge (a : A) (o : Option (ℝ × Finset A)) :
    (need (charge a o)).card ≤ (need o).card + 1 := by
  cases o with
  | none => simp [charge, need]
  | some x => exact card_insert_le a x.2

/-- Even a failed or overlapping guess cannot charge more than the sum of
the two occurrence budgets. The address count can be strictly smaller. -/
theorem requests (t : Program A V) (mem : A → Option V) (xs : List I) (g m : Finset I) :
    (need ((t.plan xs g m).run mem)).card ≤ g.card + m.card := by
  induction t generalizing xs g m with
  | abort => simp [plan, Plan.run, need]
  | leaf r => simp only [plan]; split <;> simp [Plan.run, need]
  | test a yes no iy ino =>
    cases xs with
    | nil => simp [plan, Plan.run, need]
    | cons i is =>
      rw [plan]
      split
      · rename_i hg
        cases hm : mem a with
        | none => simp [Plan.run, hm, need]
        | some w =>
          simp only [Plan.run, hm]
          apply (need_charge _ _).trans
          have h := iy w is (g.erase i) m
          have := card_erase_add_one hg
          omega
      · split
        · rename_i hi
          cases hm : mem a with
          | none => simp [Plan.run, hm, need]
          | some w =>
            simp only [Plan.run, hm]
            apply (need_charge _ _).trans
            have h := ino is g (m.erase i)
            have := card_erase_add_one hi
            omega
        · exact ino is g m

/-- Run one guess with a terminal weight on the set of missed occurrences. -/
def branch : Tree → List I → Finset I → (Finset I → ℝ) → ℝ
  | .abort, _, _, _ => 0
  | .leaf r, _, g, f => if g = ∅ then r * f ∅ else 0
  | .forced _, [], _, _ | .split .., [], _, _ => 0
  | .forced n, i :: is, g, f => if i ∈ g then 0 else branch n is g f
  | .split y n, i :: is, g, f =>
    if i ∈ g then branch y is (g.erase i) f
    else branch n is g (fun d => f (insert i d))

theorem branch_congr (t : Tree) (xs : List I) (g : Finset I) (f f' : Finset I → ℝ)
    (h : ∀ d ⊆ xs.toFinset, f d = f' d) :
    branch t xs g f = branch t xs g f' := by
  induction t generalizing xs g f f' with
  | abort => rfl
  | leaf r => simp [branch, h ∅ (empty_subset _)]
  | forced n ih =>
    cases xs with
    | nil => rfl
    | cons i is =>
      rw [branch, branch]
      split
      · rfl
      · exact ih is g f f' fun d hd => h d (hd.trans (by simp))
  | split y n iy ino =>
    cases xs with
    | nil => rfl
    | cons i is =>
      rw [branch, branch]
      split
      · exact iy is _ f f' fun d hd => h d (hd.trans (by simp))
      · apply ino
        intro d hd
        exact h _ (by simpa only [List.toFinset_cons] using insert_subset_insert i hd)

theorem branch_zero (t : Tree) (xs : List I) (g : Finset I) :
    branch t xs g (fun _ => 0) = 0 := by
  induction t generalizing xs g with
  | abort => rfl
  | leaf r => simp [branch]
  | forced n ih => cases xs <;> simp [branch, ih]
  | split y n iy ino => cases xs <;> simp [branch, iy, ino]

private theorem erased (m d : Finset I) (i : I) :
    m.erase i ⊆ d ↔ m ⊆ insert i d := by
  constructor
  · intro h a ha
    by_cases he : a = i
    · simp [he]
    · exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,ha⟩))
  · intro h a ha
    exact (mem_insert.mp (h (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1

/-- At full memory a plan gives the signed leaf exactly when every monomial
index is a missed change. Positions are distinct, addresses need not be. -/
theorem monomial (t : Program A V) (mem : A → Option V) (xs : List I) (g m : Finset I)
    (hx : xs.Nodup) :
    value ((t.plan xs g m).run mem) =
      branch (t.tree mem) xs g (fun d => if m ⊆ d then 1 else 0) := by
  induction t generalizing xs g m with
  | abort => rfl
  | leaf v =>
    by_cases hg : g = ∅ <;> by_cases hm : m = ∅ <;>
      simp [plan, tree, branch, hg, hm, Plan.run, value]
  | test a yes no iy ino =>
    cases xs with
    | nil => cases ha : mem a <;> simp [plan, tree, ha, branch, Plan.run, value]
    | cons i is =>
      obtain ⟨hi,hxs⟩ := List.nodup_cons.mp hx
      by_cases hg : i ∈ g
      · cases ha : mem a with
        | none => simp [plan, tree, ha, branch, hg, Plan.run, value]
        | some w =>
          simp only [plan, tree, ha, branch, if_pos hg, Plan.run, val_charge]
          exact iy w is _ _ hxs
      · by_cases hm : i ∈ m
        · cases ha : mem a with
          | none =>
            simp only [plan, tree, ha, branch, if_neg hg, if_pos hm, Plan.run]
            change 0 = _
            apply (branch_zero (no.tree mem) is g).symm.trans
            apply branch_congr
            intro d hd
            have hno : ¬m ⊆ d := fun h => hi (List.mem_toFinset.mp (hd (h hm)))
            simp [hno]
          | some w =>
            simp only [plan, tree, ha, branch, if_neg hg, if_pos hm, Plan.run, val_charge]
            rw [ino is g _ hxs]
            apply branch_congr
            intro d _
            simp only [erased]
        · cases ha : mem a with
          | none =>
            simp only [plan, tree, ha, branch, if_neg hg, if_neg hm]
            exact ino is g m hxs
          | some w =>
            simp only [plan, tree, ha, branch, if_neg hg, if_neg hm]
            rw [ino is g m hxs]
            apply branch_congr
            intro d _
            simp only [← erased, erase_eq_of_notMem hm]

/-- Commute a finite linear combination with a fixed guess, before summing
over guesses. -/
theorem branch_linear (t : Tree) (xs : List I) (g : Finset I) (s : Finset B)
    (c : B → ℝ) (f : B → Finset I → ℝ) :
    (∑ b ∈ s, c b * branch t xs g (f b)) =
      branch t xs g (fun d => ∑ b ∈ s, c b * f b d) := by
  induction t generalizing xs g f with
  | abort => simp [branch]
  | leaf r =>
    by_cases hg : g = ∅
    · simp only [branch, if_pos hg, Finset.mul_sum]
      exact sum_congr rfl fun b _ => mul_left_comm _ _ _
    · simp [branch, hg]
  | forced n ih =>
    cases xs with
    | nil => simp [branch]
    | cons i is =>
      by_cases hg : i ∈ g
      · simp [branch, hg]
      · simpa only [branch, if_neg hg] using ih is g f
  | split y n iy ino =>
    cases xs with
    | nil => simp [branch]
    | cons i is =>
      by_cases hg : i ∈ g
      · simpa only [branch, if_pos hg] using iy is (g.erase i) f
      · simpa only [branch, if_neg hg] using ino is g (fun b d => f b (insert i d))

theorem values (t : Program A V) (mem : A → Option V) (xs : List I)
    (g m : Finset I) (h : (t.tree mem).Bounded) :
    |value ((t.plan xs g m).run mem)| ≤ 1 := by
  induction t generalizing xs g m with
  | abort => simp [plan, Plan.run, value]
  | leaf v =>
    change |v| ≤ 1 at h
    rw [plan]
    split
    · exact h
    · simp [Plan.run, value]
  | test a yes no iy ino =>
    cases xs with
    | nil => simp [plan, Plan.run, value]
    | cons i is =>
      cases ha : mem a with
      | none =>
        simp only [tree, ha, Tree.Bounded] at h
        rw [plan]
        split
        · simp [Plan.run, ha, value]
        · split
          · simp [Plan.run, ha, value]
          · exact ino is g m h
      | some w =>
        simp only [tree, ha, Tree.Bounded] at h
        rw [plan]
        split
        · simp only [Plan.run, ha, val_charge]
          exact iy w is _ _ h.1
        · split
          · simp only [Plan.run, ha, val_charge]
            exact ino is _ _ h.2
          · exact ino is g m h.2

private theorem group_list (t : Tree) (j e : ℕ) :
    t.group j e = ((t.words j e).map t.score).sum :=
  List.sum_toFinset _ (t.words_nodup j e)

private theorem padded (t : Tree) (j : ℕ) (P : ℕ → ℝ) (d : ℕ) (h : t.depth ≤ d) :
    t.eval j P = ∑ e ∈ range (d+1), t.group j e * P e := by
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro e _ he
  have hem : (t.words j e).toFinset = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    exact he (mem_range.mpr (Nat.lt_succ_of_le (t.words_misses_le (List.mem_toFinset.mp hw))))
  simp [Tree.group, hem]

private theorem group_forced (n : Tree) (j e : ℕ) :
    (Tree.forced n).group j e = n.group j e := rfl

private theorem group_split₀ (y n : Tree) (e : ℕ) :
    (Tree.split y n).group 0 (e+1) = n.group 0 e := by
  rw [group_list, group_list, Tree.words, List.map_map]
  rfl

private theorem group_split₁ (y n : Tree) (j e : ℕ) :
    (Tree.split y n).group (j+1) (e+1) = y.group j (e+1) + n.group (j+1) e := by
  rw [group_list, group_list, group_list, Tree.words, List.map_append,
    List.sum_append, List.map_map, List.map_map]
  rfl

private theorem group_split_first (y n : Tree) (j : ℕ) :
    (Tree.split y n).group (j+1) 0 = y.group j 0 := by
  rw [group_list, group_list, Tree.words, List.map_map]
  rfl

private theorem eval_forced (n : Tree) (j : ℕ) (P : ℕ → ℝ) :
    (Tree.forced n).eval j P = n.eval j P := by
  rw [padded n j P (n.depth+1) (Nat.le_succ _)]
  simp only [Tree.eval, Tree.depth, group_forced]

private theorem eval_split₀ (y n : Tree) (P : ℕ → ℝ) :
    (Tree.split y n).eval 0 P = n.eval 0 (fun e => P (e+1)) := by
  rw [padded n 0 _ _ (Nat.le_max_right y.depth n.depth), Tree.eval, sum_range_succ']
  simp only [Tree.depth, group_split₀]
  have h : (Tree.split y n).group 0 0 = 0 := by simp [Tree.group, Tree.words]
  rw [h, zero_mul, add_zero]

private theorem eval_split₁ (y n : Tree) (j : ℕ) (P : ℕ → ℝ) :
    (Tree.split y n).eval (j+1) P = y.eval j P + n.eval (j+1) (fun e => P (e+1)) := by
  let d := max y.depth n.depth
  rw [padded y j _ (d+1) (Nat.le_succ_of_le (Nat.le_max_left _ _)),
    padded n (j+1) _ d (Nat.le_max_right _ _), Tree.eval, sum_range_succ',
    sum_range_succ' (fun e => y.group j e * P e)]
  simp only [Tree.depth, d, group_split_first, group_split₁, add_mul, sum_add_distrib]
  exact add_right_comm _ _ _


/-- All positive sets of at most j positions. This enumeration has no
dependence on the dictionary, even if some guesses cannot be realized. -/
def guesses : List I → ℕ → Finset (Finset I)
  | [], _ => {∅}
  | _ :: is, 0 => guesses is 0
  | i :: is, j+1 => (guesses is j).image (insert i) ∪ guesses is (j+1)

theorem mem_guesses (xs : List I) (j : ℕ) (g : Finset I) :
    g ∈ guesses xs j ↔ g ⊆ xs.toFinset ∧ g.card ≤ j := by
  induction xs generalizing j g with
  | nil =>
    simp only [guesses, mem_singleton, List.toFinset_nil, subset_empty]
    exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩
  | cons i is ih =>
    cases j with
    | zero =>
      rw [guesses, ih]
      by_cases hg : g = ∅
      · simp [hg]
      · simp [hg]
    | succ j =>
      rw [guesses, mem_union, mem_image, List.toFinset_cons]
      constructor
      · rintro (⟨u,hu,rfl⟩ | hg)
        · obtain ⟨hsub,hcard⟩ := (ih j u).mp hu
          exact ⟨insert_subset_insert i hsub,
            (card_insert_le _ _).trans (Nat.succ_le_succ hcard)⟩
        · obtain ⟨hsub,hcard⟩ := (ih (j+1) g).mp hg
          exact ⟨hsub.trans (subset_insert _ _),hcard⟩
      · rintro ⟨hsub,hcard⟩
        have he := (erased g is.toFinset i).mpr hsub
        by_cases hi : i ∈ g
        · exact .inl ⟨g.erase i, (ih j _).mpr ⟨he, by
            have := card_erase_add_one hi
            omega⟩, insert_erase hi⟩
        · rw [erase_eq_of_notMem hi] at he
          exact .inr ((ih (j+1) g).mpr ⟨he,hcard⟩)

private theorem fresh {i : I} {is : List I} (hi : i ∉ is) {j : ℕ} {g : Finset I}
    (hg : g ∈ guesses is j) : i ∉ g :=
  fun h => hi (List.mem_toFinset.mp (((mem_guesses is j g).mp hg).1 h))

private theorem sum_cons {i : I} {is : List I} (hi : i ∉ is) (j : ℕ)
    (f : Finset I → ℝ) :
    (∑ g ∈ guesses (i :: is) (j+1), f g) =
    (∑ g ∈ guesses is j, f (insert i g)) + ∑ g ∈ guesses is (j+1), f g := by
  have hd : Disjoint ((guesses is j).image (insert i)) (guesses is (j+1)) := by
    refine disjoint_left.mpr ?_
    intro g hg hg'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact fresh hi hg' (mem_insert_self _ _)
  rw [guesses, sum_union hd, sum_image]
  intro a ha b hb hab
  have he := congrArg (fun s : Finset I => s.erase i) hab
  simpa only [erase_insert (fresh hi ha), erase_insert (fresh hi hb)] using he

private theorem sum_negative (n : Tree) {i : I} {is : List I} (hi : i ∉ is)
    (j : ℕ) (P : ℕ → ℝ) :
    (∑ g ∈ guesses is j, branch n is g (fun d => P (insert i d).card)) =
    ∑ g ∈ guesses is j, branch n is g (fun d => P (d.card+1)) := by
  refine sum_congr rfl fun g _ => branch_congr n is g _ _ ?_
  intro d hd
  have h : i ∉ d := fun hm => hi (List.mem_toFinset.mp (hd hm))
  rw [card_insert_of_notMem h]

/-- Reindex the signed sum over public guesses by the analytical tree's
compressed choice strings. Unused positive guesses are forbidden by branch. -/
theorem sum_branches (t : Tree) (xs : List I) (j : ℕ) (P : ℕ → ℝ)
    (hx : xs.Nodup) (hd : t.depth ≤ xs.length) :
    (∑ g ∈ guesses xs j, branch t xs g (fun d => P d.card)) = t.eval j P := by
  induction t generalizing xs j P with
  | abort => simp [branch, Tree.eval, Tree.group, Tree.words]
  | leaf r =>
    rw [sum_eq_single (∅ : Finset I)]
    · simp [branch, Tree.eval, Tree.depth, Tree.group, Tree.words, Tree.score, Tree.read]
    · intro g _ hne
      simp [branch,hne]
    · intro h
      exact (h ((mem_guesses _ _ _).mpr ⟨empty_subset _,by simp⟩)).elim
  | forced n ih =>
    cases xs with
    | nil => simp [Tree.depth] at hd
    | cons i is =>
      obtain ⟨hi,hxs⟩ := List.nodup_cons.mp hx
      have hn : n.depth ≤ is.length := Nat.succ_le_succ_iff.mp hd
      rw [eval_forced, ← ih is j P hxs hn]
      have sub : guesses is j ⊆ guesses (i :: is) j := by
        intro g hg
        obtain ⟨hs,hc⟩ := (mem_guesses _ _ _).mp hg
        exact (mem_guesses _ _ _).mpr ⟨hs.trans (by simp),hc⟩
      symm
      apply Eq.trans _ (sum_subset sub _)
      · refine sum_congr rfl fun g hg => ?_
        rw [branch, if_neg (fresh hi hg)]
      · intro g hg hnot
        obtain ⟨hs,hc⟩ := (mem_guesses _ _ _).mp hg
        have hm : i ∈ g := by
          by_contra h
          rw [List.toFinset_cons, ← erased, erase_eq_of_notMem h] at hs
          exact hnot ((mem_guesses _ _ _).mpr ⟨hs,hc⟩)
        rw [branch, if_pos hm]
  | split y n iy ino =>
    cases xs with
    | nil => simp [Tree.depth] at hd
    | cons i is =>
      obtain ⟨hi,hxs⟩ := List.nodup_cons.mp hx
      have h := max_le_iff.mp (show max y.depth n.depth ≤ is.length from
        Nat.succ_le_succ_iff.mp hd)
      cases j with
      | zero =>
        rw [guesses, eval_split₀, ← ino is 0 _ hxs h.2, ← sum_negative n hi]
        refine sum_congr rfl fun g hg => ?_
        rw [branch, if_neg (fresh hi hg)]
      | succ j =>
        rw [sum_cons hi, eval_split₁, ← iy is j P hxs h.1,
          ← ino is (j+1) _ hxs h.2, ← sum_negative n hi]
        congr 1
        · refine sum_congr rfl fun g hg => ?_
          rw [branch, if_pos (mem_insert_self _ _), erase_insert (fresh hi hg)]
        · refine sum_congr rfl fun g hg => ?_
          rw [branch, if_neg (fresh hi hg)]

/-- Compile every term using only its positive set, its monomial and the
public program. This exact identity holds separately for each dictionary. -/
theorem expand (t : Program A V) (mem : A → Option V) (xs : List I) (j : ℕ)
    (s : Finset B) (c : B → ℝ) (m : B → Finset I) (P : ℕ → ℝ)
    (hx : xs.Nodup) (hd : (t.tree mem).depth ≤ xs.length)
    (hp : ∀ d : Finset I, P d.card = ∑ b ∈ s, if m b ⊆ d then c b else 0) :
    (∑ z ∈ (guesses xs j) ×ˢ s, c z.2 * value ((t.plan xs z.1 (m z.2)).run mem)) =
      (t.tree mem).eval j P := by
  rw [sum_product, ← sum_branches _ _ _ _ hx hd]
  refine sum_congr rfl fun g _ => ?_
  simp only [monomial t mem xs _ _ hx]
  rw [branch_linear _ _ _ s c (fun b d => if m b ⊆ d then 1 else 0)]
  apply branch_congr
  intro d _
  simp [hp d]

/-- A single independent Bernoulli mask shared by all guesses and monomials
has the indicated expectation, including when addresses repeat. -/
theorem expected (t : Program A V) (mem : A → Option V) (xs : List I) (j : ℕ)
    (s : Finset B) (c : B → ℝ) (m : B → Finset I) (P : ℕ → ℝ)
    (hx : xs.Nodup) (hd : (t.tree mem).depth ≤ xs.length)
    (hp : ∀ d : Finset I, P d.card = ∑ b ∈ s, if m b ⊆ d then c b else 0)
    (p : ℝ) (h : 0 < p) (as : List A) (ha : as.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ as.toFinset) :
    Mask.expect p as (decoder p mem ((guesses xs j) ×ˢ s)
      (fun z => c z.2) (fun z => t.plan xs z.1 (m z.2))) = (t.tree mem).eval j P := by
  rw [expect_decoder h ha hs]
  exact expand t mem xs j s c m P hx hd hp


/-! ## Independent query states and one public batch program -/

omit [DecidableEq A]

/-- Continue after a returning leaf. Rejected queries reject their batch. -/
def continueWith : Program A V → (ℝ → Program A V) → Program A V
  | .abort, _ => .abort
  | .leaf r, f => f r
  | .test a yes no, f => .test a
      (fun w => (yes w).continueWith f) (no.continueWith f)

theorem continue_result (t : Program A V) (mem : A → Option V) (f : ℝ → Program A V) :
    ((t.continueWith f).tree mem).result =
      (t.tree mem).result.bind (fun r => ((f r).tree mem).result) := by
  induction t with
  | abort | leaf => rfl
  | test a yes no iy ino =>
    cases h : mem a <;> simp [continueWith, tree, h, Tree.result, iy, ino]

/-- The budgets required of a tree in the verification argument. The positive
budget is needed only if the true execution returns. -/
def Within (mem : A → Option V) (n j : ℕ) (t : Program A V) : Prop :=
  (t.tree mem).depth ≤ n ∧ (t.tree mem).Bounded ∧
    ((t.tree mem).result ≠ none → (t.tree mem).needed ≤ j)

theorem continue_within {t : Program A V} {mem : A → Option V} {n j n' j' : ℕ}
    (ht : Within mem n j t) (f : ℝ → Program A V)
    (hf : ∀ r, |r| ≤ 1 → Within mem n' j' (f r)) :
    Within mem (n+n') (j+j') (t.continueWith f) := by
  induction t generalizing n j with
  | abort => simp [Within, continueWith, tree, Tree.depth, Tree.needed, Tree.Bounded]
  | leaf r =>
    obtain ⟨hd,hb,hp⟩ := hf r ht.2.1
    exact ⟨hd.trans (Nat.le_add_left _ _),hb,fun h => (hp h).trans (Nat.le_add_left _ _)⟩
  | test a yes no iy ino =>
    cases hm : mem a with
    | none =>
      simp only [Within, continueWith, tree, hm, Tree.depth, Tree.needed,
        Tree.Bounded, Tree.result] at ht ⊢
      obtain ⟨hd,hb,hp⟩ := ino (n := n-1) (j := j)
        ⟨by omega,ht.2.1,ht.2.2⟩
      exact ⟨by omega,hb,hp⟩
    | some w =>
      simp only [Within, continueWith, tree, hm, Tree.depth, Tree.needed,
        Tree.Bounded, Tree.result] at ht ⊢
      have hy : Within mem (n-1) (j-1) (yes w) := by
        refine ⟨by omega, ht.2.1.1, fun h => ?_⟩
        have := ht.2.2 h
        omega
      have hn : Within mem (n-1) ((no.tree mem).needed) no :=
        ⟨by omega, ht.2.1.2, fun _ => le_rfl⟩
      obtain ⟨hd₁,hb₁,hp⟩ := iy w hy
      obtain ⟨hd₂,hb₂,_⟩ := ino hn
      refine ⟨by omega,⟨hb₁,hb₂⟩,fun hr => ?_⟩
      have h₁ := hp hr
      have h₂ : ((yes w).tree mem).result ≠ none := by
        intro he
        apply hr
        rw [continue_result, he]
        rfl
      have h₃ := ht.2.2 h₂
      omega

/-- Run every query even when it contributes the constant factor one. The
public program combines the predicted signs without seeing the dictionary. -/
def publicProgram : List (Program A V) → Program A V
  | [] => .leaf 1
  | t :: ts => t.continueWith fun r =>
    (publicProgram ts).continueWith fun x => .leaf (r*x)

theorem publicProgram_result (ts : List (Program A V)) (mem : A → Option V) :
    ((publicProgram ts).tree mem).result =
      ts.foldr (fun t acc => (t.tree mem).result.bind fun r =>
        acc.bind fun x => some (r*x)) (some 1) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [publicProgram, continue_result, tree, Tree.result, ih, List.foldr_cons]

theorem publicProgram_ideal (ts : List (Program A V)) (mem : A → Option V) :
    ((publicProgram ts).tree mem).ideal =
      (ts.map (fun t => (t.tree mem).ideal)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    simp only [publicProgram, Tree.ideal, continue_result, tree, Tree.result]
    cases (t.tree mem).result <;> cases ((publicProgram ts).tree mem).result <;> simp

theorem publicProgram_within (ts : List (Program A V)) (mem : A → Option V) (n j : ℕ)
    (h : ∀ t ∈ ts, Within mem n j t) :
    Within mem (ts.length * n) (ts.length * j) (publicProgram ts) := by
  induction ts with
  | nil => simp [Within, publicProgram, tree, Tree.depth, Tree.Bounded, Tree.needed]
  | cons t ts ih =>
    have ht := h t (List.mem_cons_self ..)
    have hs := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ n,
      Nat.add_comm _ j, publicProgram]
    apply continue_within ht
    intro r hr
    have hb : ∀ x : ℝ, |x| ≤ 1 → Within mem 0 0 (.leaf (r*x)) := by
      intro x hx
      refine ⟨le_rfl, ?_, fun _ => le_rfl⟩
      change |r*x| ≤ 1
      rw [abs_mul]
      exact (mul_le_mul hr hx (abs_nonneg x) zero_le_one).trans (by simp)
    exact continue_within hs _ hb

end Program
end RangeParity.Compile
