import RangeParity.Batching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Load test for independent queries

The input type may itself be a subset of the queries. We assume every
vertex in a fixed layer has mass at most 2/k under the uniform law on
that type. There is no independence assumption between layers.
-/

noncomputable section
namespace RangeParity.Load
open Finset RangeParity.Moment

variable {Q V : Type*} [DecidableEq V] {k d : ℕ}

/-- All batch indices with the same vertex as index i. -/
def peers (v : Q → V) (x : Fin k → Q) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => v (x j) = v (x i)

def marked (v : Fin d → Q → V) (x : Fin k → Q) : Finset (Fin d × Fin k) :=
  univ.filter fun t => 32768 < (peers (v t.1) x t.2).card

def regular (v : Fin d → Q → V) (x : Fin k → Q) : Bool :=
  decide (8192 * (marked v x).card ≤ d * k)

theorem load_of_unmarked (v : Fin d → Q → V) (x : Fin k → Q) (t : Fin d × Fin k)
    (ht : t ∉ marked v x) : (peers (v t.1) x t.2).card ≤ 32768 := by
  exact le_of_not_gt fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)

variable [Fintype Q]

/-- A cardinality form of the 2/k fiber bound, avoiding division. -/
def Small (k : ℕ) (v : Q → V) : Prop :=
  ∀ a, k * (univ.filter fun q => v q = a).card ≤ 2 * Fintype.card Q

def collision (v : Q → V) (x : Fin k → Q) (i j : Fin k) : ℕ :=
  if j ≠ i ∧ v (x j) = v (x i) then 1 else 0

/-- Swap a coordinate with a fresh query. The counted pair must have
different indices, otherwise the collision indicator is zero. -/
theorem pair_bound [Nonempty Q] (v : Q → V) (h : Small k v) (i j : Fin k) :
    k * (∑ x : Fin k → Q, collision v x i j) ≤ 2 * Fintype.card (Fin k → Q) := by
  by_cases hji : j = i
  · simp [collision, hji]
  let swap := fun z : (Fin k → Q) × Q => (Function.update z.1 j z.2, z.1 j)
  have hi : Function.Involutive swap := by
    rintro ⟨x, q⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  have he := Fintype.sum_equiv (Function.Involutive.toPerm swap hi)
    (fun z => collision v z.1 i j)
    (fun z => if v z.2 = v (z.1 i) then (1 : ℕ) else 0)
    (by
      rintro ⟨x, q⟩
      change collision v x i j =
        if v (x j) = v (Function.update x j q i) then 1 else 0
      simp [collision, hji, Function.update_of_ne (Ne.symm hji)])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [sum_const, card_univ, smul_eq_mul,
    ← mul_sum, sum_boole, Nat.cast_id] at he
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Q))
  rw [mul_left_comm, he, mul_sum]
  calc
    _ ≤ ∑ _x : Fin k → Q, 2 * Fintype.card Q := sum_le_sum (fun x _ => h (v (x i)))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

omit [Fintype Q] in
theorem visit_cost (v : Q → V) (x : Fin k → Q) (i : Fin k) :
    32768 * (if 32768 < (peers v x i).card then 1 else 0) ≤
      ∑ j, collision v x i j := by
  have he : (univ.filter fun j => j ≠ i ∧ v (x j) = v (x i)) = (peers v x i).erase i := by
    ext j
    simp [peers]
  have hm : i ∈ peers v x i := by simp [peers]
  unfold collision
  rw [sum_boole, he, Nat.cast_id]
  have hcard := card_erase_add_one hm
  split <;> omega

theorem visit_bound [Nonempty Q] (v : Q → V) (h : Small k v) (i : Fin k) :
    32768 * (∑ x : Fin k → Q, if 32768 < (peers v x i).card then 1 else 0) ≤
      2 * Fintype.card (Fin k → Q) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt i.isLt)
  calc
    _ ≤ k * ∑ x : Fin k → Q, ∑ j, collision v x i j := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      exact sum_le_sum (fun x _ => visit_cost v x i)
    _ = ∑ j, k * ∑ x : Fin k → Q, collision v x i j := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _j : Fin k, 2 * Fintype.card (Fin k → Q) :=
      sum_le_sum (fun j _ => pair_bound v h i j)
    _ = _ := by simp

theorem total_bound [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    32768 * (∑ x : Fin k → Q, (marked v x).card) ≤
      (d * k) * (2 * Fintype.card (Fin k → Q)) := by
  have he (x : Fin k → Q) : (marked v x).card =
      ∑ t : Fin d × Fin k, if 32768 < (peers (v t.1) x t.2).card then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp_rw [he]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _t : Fin d × Fin k, 2 * Fintype.card (Fin k → Q) :=
      sum_le_sum (fun t _ => visit_bound _ (h t.1) t.2)
    _ = _ := by simp

theorem regular_count [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    Fintype.card (Fin k → Q) ≤
      2 * (univ.filter fun x : Fin k → Q => regular v x = true).card := by
  by_cases hdk : d * k = 0
  · have hz (x : Fin k → Q) : regular v x = true := by
      have hb : (marked v x).card ≤ d * k := by
        simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using
          (card_le_univ (marked v x))
      rw [hdk] at hb
      simp [regular, Nat.eq_zero_of_le_zero hb]
    simp [hz]
    omega
  have hc := total_bound v h
  have hx (x : Fin k → Q) :
      d * k ≤ d * k * (if regular v x then 1 else 0) + 8192 * (marked v x).card := by
    unfold regular
    simp only [decide_eq_true_eq]
    split <;> omega
  have hs := sum_le_sum (s := univ) (fun x _ => hx x)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_boole, Nat.cast_id] at hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hdk)
  rw [mul_comm (Fintype.card _) (d*k)] at hs
  rw [mul_left_comm (d*k) 2] at hc ⊢
  omega

theorem regular_mean [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    (1 / 2 : ℝ) ≤ mean (fun x : Fin k → Q => if regular v x then 1 else 0) := by
  have hc : (0 : ℝ) < Fintype.card (Fin k → Q) := by positivity
  rw [mean, sum_boole, le_inv_mul_iff₀ hc]
  have hh : (Fintype.card (Fin k → Q) : ℝ) ≤
      2 * ((univ.filter fun x : Fin k → Q => regular v x = true).card : ℝ) := by
    exact_mod_cast regular_count v h
  linarith

open RangeParity.Batching

/-- The unconditioned fiber bound passes to the successful queries, with
at most a factor of two loss at density at least one half. -/
theorem small_on_good [Nonempty Q] (v : Q → V) (f : Q → Bool)
    (hv : ∀ a, k * (univ.filter fun q => v q = a).card ≤ Fintype.card Q)
    (hf : (1 / 2 : ℝ) ≤ density f) :
    Small k (fun q : Good f => v q.val) := by
  have hc : (0 : ℝ) < Fintype.card Q := by positivity
  rw [density, mean, sum_boole, ← Fintype.card_subtype, le_inv_mul_iff₀ hc] at hf
  have hh : Fintype.card Q ≤ 2 * Fintype.card (Good f) := by
    have hr : (Fintype.card Q : ℝ) ≤ 2 * Fintype.card (Good f) := by
      unfold Good
      linarith
    exact_mod_cast hr
  intro a
  refine le_trans (Nat.mul_le_mul_left k ?_) ((hv a).trans hh)
  apply card_le_card_of_injOn (fun q : Good f => q.val)
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h

/-- The regularity input of the batch theorem follows from the layer fibers. -/
theorem conditional [Nonempty Q] (v : Fin d → Q → V) (f : Q → Bool)
    (hv : ∀ l a, k * (univ.filter fun q => v l q = a).card ≤ Fintype.card Q)
    (hf : (1 / 2 : ℝ) ≤ density f) :
    (1 / 2 : ℝ) ≤ conditionalRegularity (k := k) f (regular v) := by
  have hc : (0 : ℝ) < Fintype.card Q := by positivity
  have hf' := hf
  rw [density, mean, sum_boole, ← Fintype.card_subtype, le_inv_mul_iff₀ hc] at hf'
  haveI : Nonempty (Good f) := by
    apply Fintype.card_pos_iff.mp
    have hr : (0 : ℝ) < Fintype.card (Good f) := by
      unfold Good
      linarith
    exact_mod_cast hr
  exact regular_mean (k := k) (fun l (q : Good f) => v l q.val)
    (fun l => small_on_good (v l) f (hv l) hf)

/-- Instantiation of the average all-correct regular batch bound.
Only the single-query success probability and the original vertex fiber
bounds are required. -/
theorem batch_lower_of_fibers {X : Type*} [Fintype X] [Nonempty X] [Nonempty Q]
    (hk : 16 ≤ k) (success : X → Q → Bool) (v : Fin d → Q → V)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hv : ∀ l a, k * (univ.filter fun q => v l q = a).card ≤ Fintype.card Q) :
    (58 / 100 : ℝ) ^ k ≤
      mean (fun x => batchMass (k := k) (success x) (regular v)) := by
  exact batch_lower hk success (regular v) hs
    (fun x hx => conditional v (success x) hv (le_trans (by norm_num) hx))

end RangeParity.Load
