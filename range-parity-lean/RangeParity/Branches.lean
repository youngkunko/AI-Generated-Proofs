import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Adaptive enumeration at fresh tests

Fix the memory, tapes, batch and the first mask. Contract deterministic
work between consecutive *fresh* tests, including reuse of old test answers.
A forced node is a test of an unchanged address. A split tests a changed
address. Its positive and negative continuations may be unrelated.

The branch code retains only the choices at splits. We prove it determines
the full feasible guess string, enumerate the exact error classes, count
them by Pascal's recursion and bound the signed filtering error. The
numerical approximation bound on the supplied filter is an explicit input.
-/

namespace RangeParity.Branches

noncomputable section

inductive Tree where
  | abort
  | leaf (value : ℝ)
  | forced (next : Tree)
  | split (positive negative : Tree)

namespace Tree

/-- Full execution, rejecting impossible, incomplete and unused guesses. -/
def run : Tree → List Bool → Option ℝ
  | .leaf v, [] => some v
  | .forced t, false :: w => t.run w
  | .split p _, true :: w => p.run w
  | .split _ n, false :: w => n.run w
  | _, _ => none

/-- Only a split consumes a bit of the compressed string. -/
def read : Tree → List Bool → Option ℝ
  | .leaf v, [] => some v
  | .forced t, w => t.read w
  | .split p _, true :: w => p.read w
  | .split _ n, false :: w => n.read w
  | _, _ => none

def encode : Tree → List Bool → List Bool
  | .forced t, _ :: w => t.encode w
  | .split p _, true :: w => true :: p.encode w
  | .split _ n, false :: w => false :: n.encode w
  | _, w => w

def decode : Tree → List Bool → List Bool
  | .forced t, w => false :: t.decode w
  | .split p _, true :: w => true :: p.decode w
  | .split _ n, false :: w => false :: n.decode w
  | _, w => w

theorem run_decode (t : Tree) (w : List Bool) : t.run (t.decode w) = t.read w := by
  induction t generalizing w with
  | abort => simp [run, read]
  | leaf v => cases w <;> rfl
  | forced t ih => exact ih w
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, run, read, ip, ineg]

theorem encode_decode (t : Tree) (w : List Bool) : t.encode (t.decode w) = w := by
  induction t generalizing w with
  | abort => rfl
  | leaf v => rfl
  | forced t ih => exact ih w
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, encode, ip, ineg]

theorem decode_encode (t : Tree) {w : List Bool} (hw : t.run w ≠ none) :
    t.decode (t.encode w) = w := by
  induction t generalizing w with
  | abort => simp [run] at hw
  | leaf v => rfl
  | forced t ih =>
    cases w with
    | nil => simp [run] at hw
    | cons b w =>
      cases b with
      | false => exact congrArg (List.cons false) (ih hw)
      | true => simp [run] at hw
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases b with
      | false => exact congrArg (List.cons false) (ineg hw)
      | true => exact congrArg (List.cons true) (ip hw)

/-- Distinct feasible full strings cannot share a code. -/
theorem code_injective (t : Tree) {u v : List Bool} (hu : t.run u ≠ none)
    (hv : t.run v ≠ none) (h : t.encode u = t.encode v) : u = v := by
  calc
    u = t.decode (t.encode u) := (t.decode_encode hu).symm
    _ = t.decode (t.encode v) := congrArg t.decode h
    _ = v := t.decode_encode hv

theorem decode_positives (t : Tree) (w : List Bool) :
    (t.decode w).count true = w.count true := by
  induction t generalizing w with
  | abort => rfl
  | leaf v => rfl
  | forced t ih => simp [decode, List.count_cons, ih]
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, List.count_cons, ip, ineg]

/-- At most J positives and exactly e missed changes. -/
def words : Tree → ℕ → ℕ → List (List Bool)
  | .abort, _, _ => []
  | .leaf _, _, 0 => [[]]
  | .leaf _, _, _ + 1 => []
  | .forced t, j, e => t.words j e
  | .split _ _, 0, 0 => []
  | .split p _, j + 1, 0 => (p.words j 0).map (List.cons true)
  | .split _ n, 0, e + 1 => (n.words 0 e).map (List.cons false)
  | .split p n, j + 1, e + 1 =>
    (p.words j (e + 1)).map (List.cons true) ++
      (n.words (j + 1) e).map (List.cons false)

theorem mem_words (t : Tree) (j e : ℕ) (w : List Bool) :
    w ∈ t.words j e ↔ t.read w ≠ none ∧ w.count true ≤ j ∧ w.count false = e := by
  induction t generalizing j e w with
  | abort => simp [words, read]
  | leaf v => cases e <;> cases w <;> simp [words, read]
  | forced t ih => exact ih j e w
  | split p n ip ineg =>
    cases w with
    | nil => cases j <;> cases e <;> simp [words, read]
    | cons b w =>
      cases b <;> cases j <;> cases e <;>
        simp [words, read, List.count_cons, ip, ineg]

theorem full_mem_words (t : Tree) (j e : ℕ) (w : List Bool) (hw : t.run w ≠ none) :
    t.encode w ∈ t.words j e ↔ w.count true ≤ j ∧ (t.encode w).count false = e := by
  have h := t.decode_positives (t.encode w)
  rw [t.decode_encode hw] at h
  rw [mem_words, ← t.run_decode, t.decode_encode hw, ← h]
  simp [hw]

def depth : Tree → ℕ
  | .abort | .leaf _ => 0
  | .forced t => t.depth + 1
  | .split p n => max p.depth n.depth + 1

theorem words_misses_le (t : Tree) {j e : ℕ} {w : List Bool}
    (hw : w ∈ t.words j e) : e ≤ t.depth := by
  induction t generalizing j e w with
  | abort => simp [words] at hw
  | leaf v => cases e <;> simp_all [words, depth]
  | forced t ih => exact Nat.le_succ_of_le (ih hw)
  | split p n ip ineg =>
    cases e with
    | zero => exact Nat.zero_le _
    | succ e =>
      cases j with
      | zero =>
        obtain ⟨u,hu,_⟩ := List.mem_map.mp hw
        exact Nat.succ_le_succ ((ineg hu).trans (Nat.le_max_right _ _))
      | succ j =>
        rcases List.mem_append.mp hw with hp | hn
        · obtain ⟨u,hu,_⟩ := List.mem_map.mp hp
          exact Nat.le_succ_of_le ((ip hu).trans (Nat.le_max_left _ _))
        · obtain ⟨u,hu,_⟩ := List.mem_map.mp hn
          exact Nat.succ_le_succ ((ineg hu).trans (Nat.le_max_right _ _))

private theorem tag_nodup (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) :
    (ws.map (List.cons b)).Nodup :=
  h.map (fun _ _ he => (List.cons.inj he).2)

theorem words_nodup (t : Tree) (j e : ℕ) : (t.words j e).Nodup := by
  induction t generalizing j e with
  | abort => simp [words]
  | leaf v => cases e <;> simp [words]
  | forced t ih => exact ih j e
  | split p n ip ineg =>
    cases j <;> cases e
    · simp [words]
    · exact tag_nodup _ (ineg _ _)
    · exact tag_nodup _ (ip _ _)
    · apply List.Nodup.append (tag_nodup _ (ip _ _)) (tag_nodup _ (ineg _ _))
      intro w hw hw'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      simp at hw'

/-- Counting complete traces directly saves one over the usual stars-and-bars
upper argument. Different completions cannot extend each other. -/
theorem words_count (t : Tree) (j e : ℕ) :
    (t.words j e).length ≤ Nat.choose (e + j) j := by
  induction t generalizing j e with
  | abort => simp [words]
  | leaf v => cases e <;> simp [words]
  | forced t ih => exact ih j e
  | split p n ip ineg =>
    cases j with
    | zero =>
      cases e with
      | zero => simp [words]
      | succ e => simpa [words] using ineg 0 e
    | succ j =>
      cases e with
      | zero => simpa [words] using ip j 0
      | succ e =>
        rw [words, List.length_append, List.length_map, List.length_map,
          Nat.succ_add e (j+1), Nat.choose_succ_succ]
        simpa only [Nat.succ_add, Nat.add_succ] using Nat.add_le_add (ip j (e+1)) (ineg (j+1) e)

/-- Unfiltered replay follows the true positive child at each split. -/
def result : Tree → Option ℝ
  | .abort => none
  | .leaf v => some v
  | .forced t => t.result
  | .split p _ => p.result

def ideal (t : Tree) : ℝ := t.result.getD 0

def needed : Tree → ℕ
  | .abort | .leaf _ => 0
  | .forced t => t.needed
  | .split p _ => p.needed + 1

def Bounded : Tree → Prop
  | .abort => True
  | .leaf v => |v| ≤ 1
  | .forced t => t.Bounded
  | .split p n => p.Bounded ∧ n.Bounded

theorem read_ideal (t : Tree) : t.read (List.replicate t.needed true) = t.result := by
  induction t with
  | abort | leaf => rfl
  | forced t ih => exact ih
  | split p n ip _ => simpa only [needed, List.replicate_succ, read, result] using ip

/-- The zero-miss class is empty on rejection, including when the rejected
true trace would exceed the positive cap. -/
theorem words_zero (t : Tree) (j : ℕ) (h : t.result ≠ none → t.needed ≤ j) :
    t.words j 0 = if t.result.isSome then [List.replicate t.needed true] else [] := by
  induction t generalizing j with
  | abort | leaf => rfl
  | forced t ih => exact ih j h
  | split p n ip _ =>
    cases j with
    | zero =>
      have hp : p.result = none := by
        by_contra hc
        exact Nat.not_succ_le_zero _ (h hc)
      simp [words, result, hp]
    | succ j =>
      have hp : p.result ≠ none → p.needed ≤ j :=
        fun hn => Nat.succ_le_succ_iff.mp (h hn)
      rw [words, ip j hp, needed, result, List.replicate_succ]
      split <;> rfl

def score (t : Tree) (w : List Bool) : ℝ := (t.read w).getD 0

theorem score_abs (t : Tree) (h : t.Bounded) (w : List Bool) : |t.score w| ≤ 1 := by
  induction t generalizing w with
  | abort => simp [score, read]
  | leaf v =>
    cases w with
    | nil => exact h
    | cons => simp [score, read]
  | forced t ih => exact ih h w
  | split p n ip ineg =>
    cases w with
    | nil => simp [score, read]
    | cons b w =>
      cases b with
      | false => exact ineg h.2 w
      | true => exact ip h.1 w

def group (t : Tree) (j e : ℕ) : ℝ :=
  ∑ w ∈ (t.words j e).toFinset, t.score w

theorem group_zero (t : Tree) (j : ℕ) (h : t.result ≠ none → t.needed ≤ j) :
    t.group j 0 = t.ideal := by
  rw [group, words_zero t j h]
  cases ho : t.result with
  | none => simp [ideal, ho]
  | some v => simp [score, read_ideal, ideal, ho]

theorem group_bound (t : Tree) (j e : ℕ) (hb : t.Bounded) :
    |t.group j e| ≤ (Nat.choose (e + j) j : ℝ) := by
  calc
    |t.group j e| ≤ ∑ w ∈ (t.words j e).toFinset, |t.score w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ (t.words j e).toFinset, (1 : ℝ) :=
      Finset.sum_le_sum (fun w _ => t.score_abs hb w)
    _ = ((t.words j e).length : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        List.toFinset_card_of_nodup (t.words_nodup j e)]
    _ ≤ _ := Nat.cast_le.mpr (t.words_count j e)

/-- Sum the scores of all feasible guesses, filtered by their number of misses. -/
def eval (t : Tree) (j : ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ e ∈ Finset.range (t.depth + 1), t.group j e * P e

end Tree

/-- Signed filtering with a general numerical majorant for each error class. -/
theorem filter_correct_of_majorant (t : Tree) (N J : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (weight : ℕ → ℕ)
    (hw : ∀ e, Nat.choose (e + J) J ≤ weight e)
    (hN : t.depth ≤ N)
    (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded)
    (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (weight (i+1) : ℝ) * |P (i+1)| ≤ ε) :
    |t.eval J P - t.ideal| ≤ ε := by
  rw [Tree.eval, Finset.sum_range_succ', t.group_zero J hJ, hP, mul_one, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Finset.range t.depth, |t.group J (i+1) * P (i+1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range t.depth, (weight (i+1) : ℝ) * |P (i+1)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((t.group_bound J (i+1) hb).trans (Nat.cast_le.mpr (hw (i+1)))) (abs_nonneg _)
    _ ≤ ∑ i ∈ Finset.range N, (weight (i+1) : ℝ) * |P (i+1)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ ≤ ε := hε

/-- The tail bound with the binomial weights in the replay inequality (5).
No sign hypothesis is needed on the filter itself. -/
theorem filter_correct (t : Tree) (N J : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (hN : t.depth ≤ N)
    (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded)
    (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (Nat.choose ((i+1) + J + 1) J : ℝ) * |P (i+1)| ≤ ε) :
    |t.eval J P - t.ideal| ≤ ε :=
  filter_correct_of_majorant t N J P ε (fun e => Nat.choose (e + J + 1) J)
    (fun e => Nat.choose_le_succ (e + J) J) hN hJ hb hP hε

end

end RangeParity.Branches
