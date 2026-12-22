import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import RangeParity.BadCharge
import RangeParity.Batching
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-!
# Cost of windows before a uniform stopping time

A full execution has 2N rounds numbered from zero. A uniform t : Fin N
chooses a prefix of length N+1+t.val. Every round is charged at most m
times over all stopping times for a translated interval of length m.
-/
noncomputable section
namespace RangeParity.WindowCost
open Finset Moment

def size (B i : ℕ) := i * B^i * B
def offset (B i : ℕ) := ∑ j ∈ range i, size B j
def epochs (D : ℕ) := Ico D (2*D)
def steps (B D : ℕ) := B^(4*D+2)
def stop {N : ℕ} (t : Fin N) := N+1+t.val
def window (B i b : ℕ) := Ico (b-offset B i-size B i) (b-offset B i)
def later (B i b : ℕ) := Ico (b-offset B i) b

variable {B D W i j N : ℕ}

@[simp] theorem epochs_card (D : ℕ) : (epochs D).card = D := by
  rw [epochs, Nat.card_Ico]
  omega

theorem epoch_bounds (_hD : 1 ≤ D) (hDW : 2*D ≤ W) (hi : i ∈ epochs D) :
    1 ≤ i ∧ i ≤ W := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  omega

theorem stop_bounds (t : Fin N) : N < stop t ∧ stop t ≤ 2*N := by
  unfold stop
  omega

theorem steps_pos (hB : 0 < B) (D : ℕ) : 0 < steps B D := Nat.pow_pos hB

theorem size_pos (hB : 0 < B) (hi : 0 < i) : 0 < size B i := by
  unfold size
  positivity

theorem size_lower (hW : 1 ≤ W) (hi : 1 ≤ i) : W^256 ≤ size (W^128) i := by
  have hb : 1 ≤ W^128 := Nat.one_le_pow _ _ (by omega)
  have h : W^128 ≤ (W^128)^i := le_self_pow₀ hb (by omega)
  calc
    _ = W^128 * W^128 := by rw [← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (h.trans (Nat.le_mul_of_pos_left _ hi))

theorem offset_succ (B i : ℕ) :
    offset B (i+1) = offset B i + size B i := by
  rw [offset, offset, sum_range_succ]

theorem offset_mono (B : ℕ) : Monotone (offset B) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem size_grows (B i : ℕ) : size B i * B ≤ size B (i+1) := by
  unfold size
  rw [pow_succ, Nat.mul_assoc i]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem offset_mul (hB : 2 ≤ B) (i : ℕ) : offset B i * B ≤ 2 * size B i := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    rw [offset_succ, Nat.add_mul]
    have h₁ := size_grows B i
    have h₂ := Nat.mul_le_mul_left (size B i) hB
    omega

theorem offset_le_size (hB : 2 ≤ B) (i : ℕ) : offset B i ≤ size B i := by
  have h₁ := offset_mul hB i
  have h₂ := Nat.mul_le_mul_left (offset B i) hB
  omega

theorem fits (hB : 2 ≤ B) (hDB : 2*D ≤ B) (hi : i ∈ epochs D) :
    offset B i + size B i ≤ steps B D := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  have hib : i ≤ B := by omega
  calc
    _ ≤ 2 * size B i := by have := offset_le_size hB i; omega
    _ ≤ B * (B * B^i * B) :=
      Nat.mul_le_mul hB (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hib))
    _ = B^(i+3) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega : i+3 ≤ 4*D+2)

theorem fits_epoch (hW : 2 ≤ W) (hDW : 2*D ≤ W) (hi : i ∈ epochs D) :
    offset (W^128) i + size (W^128) i ≤ steps (W^128) D :=
  have hw : W ≤ W^128 := le_self_pow₀ (by omega) (by decide)
  fits (hW.trans hw) (hDW.trans hw) hi

theorem window_card {b : ℕ} (hf : offset B i + size B i ≤ b) :
    (window B i b).card = size B i := by
  rw [window, Nat.card_Ico]
  omega

theorem later_card {b : ℕ} (hf : offset B i ≤ b) :
    (later B i b).card = offset B i := by
  rw [later, Nat.card_Ico]
  omega

theorem window_disjoint (B b : ℕ) (hij : i < j) :
    Disjoint (window B i b) (window B j b) := by
  have hs : offset B i + size B i ≤ offset B j := by
    rw [← offset_succ]
    exact offset_mono B hij
  refine disjoint_left.mpr ?_
  intro r hr hr'
  obtain ⟨hlo,_⟩ := mem_Ico.mp hr
  obtain ⟨_,hhi⟩ := mem_Ico.mp hr'
  omega

/-- Possible stop lengths for a fixed round belong to a single interval
of length m. This covers empty and clipped windows as well. -/
theorem multiplicity (N off m r : ℕ) :
    ((univ : Finset (Fin N)).filter fun t =>
      r ∈ Ico (stop t-off-m) (stop t-off)).card ≤ m := by
  have h : ((univ : Finset (Fin N)).filter fun t =>
      r ∈ Ico (stop t-off-m) (stop t-off)).card ≤
      (Ico (r+off+1) (r+off+1+m)).card := by
    apply card_le_card_of_injOn stop
    · intro t ht
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp ht).2
      exact mem_Ico.mpr (by omega)
    · intro t _ u _ he
      unfold stop at he
      exact Fin.ext (by omega)
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h

def total (N : ℕ) (cost : ℕ → ℝ) := ∑ r ∈ range (2*N), cost r

/-- Focal averaging for every deterministic full execution. -/
theorem sum_intervals (N off m : ℕ) (cost : ℕ → ℝ) (hc : ∀ r, 0 ≤ cost r) :
    (∑ t : Fin N, ∑ r ∈ Ico (stop t-off-m) (stop t-off), cost r) ≤
      (m:ℝ) * total N cost := by
  have he (t : Fin N) :
      (∑ r ∈ Ico (stop t-off-m) (stop t-off), cost r) =
      ∑ r ∈ range (2*N), if r ∈ Ico (stop t-off-m) (stop t-off) then cost r else 0 := by
    rw [← sum_filter]
    congr 1
    ext r
    rw [mem_filter]
    exact ⟨fun h => ⟨mem_range.mpr (by
      have := (mem_Ico.mp h).2
      have := (stop_bounds t).2
      omega),h⟩, And.right⟩
  simp_rw [he]
  rw [sum_comm, total, mul_sum]
  apply sum_le_sum
  intro r _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity N off m r) (hc r)

theorem mean_window (N B i : ℕ) (cost : ℕ → ℝ) (hc : ∀ r, 0 ≤ cost r) :
    mean (fun t : Fin N => ∑ r ∈ window B i (stop t), cost r) ≤
      (size B i:ℝ) * total N cost / N := by
  rw [mean, Fintype.card_fin, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_intervals N _ _ cost hc) (by positivity)

theorem mean_later (N : ℕ) (hB : 2 ≤ B) (i : ℕ) (cost : ℕ → ℝ) (hc : ∀ r, 0 ≤ cost r) :
    mean (fun t : Fin N => ∑ r ∈ later B i (stop t), cost r) * B ≤
      2 * (size B i:ℝ) * total N cost / N := by
  have h := sum_intervals N 0 (offset B i) cost hc
  simp only [Nat.sub_zero] at h
  have ht : 0 ≤ total N cost := sum_nonneg fun r _ => hc r
  have ho : (offset B i:ℝ) * B ≤ 2 * size B i := by exact_mod_cast offset_mul hB i
  rw [mean, Fintype.card_fin, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg B)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ho ht))

theorem offset_le_div (hB : 2 ≤ B) (i : ℕ) :
    offset B i ≤ 2*size B i/B :=
  (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr (offset_mul hB i)

section Scale

/-- A common limit for the coordinate grid and the number of operations. -/
def side (W D : ℕ) := 32*(2*D+1)*steps (W^128) D+1

theorem side_pos (W D : ℕ) : 0 < side W D := Nat.succ_pos _

theorem operations_fit {n : ℕ} (h : side W D ≤ n) :
    2 * steps (W^128) D * (4*(2*D)+1) ≤ n := by
  unfold side at h
  have ha : 2 * steps (W^128) D * (4*(2*D)+1) =
      (16*D+2)*steps (W^128) D := by ring
  rw [ha]
  exact (Nat.mul_le_mul_right _ (by omega : 16*D+2 ≤ 32*(2*D+1))).trans (by omega)

theorem steps_le_side (W D : ℕ) : steps (W^128) D ≤ side W D := by
  unfold side
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 32*(2*D+1))).trans (Nat.le_succ _)

theorem depth_lt_side (hW : 2 ≤ W) (D : ℕ) : D < side W D := by
  have hpos : 0 < steps (W^128) D := steps_pos (by positivity) _
  have h := Nat.le_mul_of_pos_right (32*(2*D+1)) hpos
  unfold side
  omega

/-- A finite width condition suffices for all the epochs to have i ≤ W. -/
theorem width_of_fit {n : ℕ} (hW : 2 ≤ W) (hs : side W D ≤ n)
    (hn : n ≤ W^(128*W)) : 2*(D+1) ≤ W := by
  have hh := (steps_le_side W D).trans (hs.trans hn)
  rw [steps, ← pow_mul] at hh
  have he : 128*(4*D+2) ≤ 128*W := by
    by_contra! h
    exact (not_lt_of_ge hh) (pow_lt_pow_right₀ (by omega : 1 < W) h)
  omega

/-- Failure to fit the next depth gives a polynomial upper bound on n.
The factor linear in D is absorbed using 2D+3 < 2^(2D+3). -/
theorem next_pow {n : ℕ} (hW : 2 ≤ W) (hD : 1 ≤ D)
    (hn : n < side W (D+1)) : n ≤ W^(1300*D) := by
  have h₁ : 32 ≤ W^5 := (show 32 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hW _)
  have h₂ : 2*(D+1)+1 ≤ W^(2*(D+1)+1) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hW _)
  unfold side steps at hn
  calc
    n ≤ 32*(2*(D+1)+1)*(W^128)^(4*(D+1)+2) := Nat.le_of_lt_succ hn
    _ ≤ W^5 * W^(2*(D+1)+1) * (W^128)^(4*(D+1)+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = W^(5+(2*(D+1)+1)+128*(4*(D+1)+2)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- In particular D is at least log n divided by 1300 log W. -/
theorem log_le {n : ℕ} (hW : 2 ≤ W) (hD : 1 ≤ D) (hn : n < side W (D+1)) :
    Real.log n ≤ 1300 * (D:ℝ) * Real.log W := by
  by_cases hz : n = 0
  · have hl := Real.log_nonneg (show (1:ℝ) ≤ W by exact_mod_cast (show 1 ≤ W by omega))
    rw [hz, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) hl
  have hpow : (n:ℝ) ≤ (W:ℝ)^(1300*D) := by exact_mod_cast next_pow hW hD hn
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Nat.cast_mul] at hl
  norm_num at hl
  exact hl

/-- Existence of a simultaneous choice of time horizon and depth, for any
specified minimum admissible depth. -/
theorem choose_depth {n D₀ : ℕ} (hW : 2 ≤ W) (hD₀ : 1 ≤ D₀)
    (hbudget : side W D₀ ≤ n) (hwidth : n ≤ W^(128*W)) :
    ∃ D : ℕ, D₀ ≤ D ∧ side W D ≤ n ∧ n < side W (D+1) ∧
      2*(D+1) ≤ W ∧ Real.log n ≤ 1300 * (D:ℝ) * Real.log W := by
  let P := fun j : ℕ => side W j ≤ n
  let D := Nat.findGreatest P n
  have hbase : D₀ ≤ n := (depth_lt_side hW D₀).le.trans hbudget
  have hmin : D₀ ≤ D := Nat.le_findGreatest hbase (show P D₀ from hbudget)
  have hfit : side W D ≤ n := Nat.findGreatest_spec hbase (show P D₀ from hbudget)
  have hnext : n < side W (D+1) := by
    apply Nat.lt_of_not_ge
    exact Nat.findGreatest_is_greatest (P := P) (n := n) (Nat.lt_succ_self D)
      ((depth_lt_side hW D).trans_le hfit)
  exact ⟨D,hmin,hfit,hnext,width_of_fit hW hfit hwidth,log_le hW (hD₀.trans hmin) hnext⟩

end Scale
end RangeParity.WindowCost
