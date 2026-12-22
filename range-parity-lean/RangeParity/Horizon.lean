import RangeParity.Inputs

/-!
# Filling the available horizon

Choose the depth using the shortest admissible execution and then extend
the number of rounds to fill the grid budget. Both the number of operations
and the grid side fit n. Conversely the number of rounds times the layer
count is at least n / 130.
-/

namespace RangeParity.Online
open WindowCost

/-- The rounding loss is less than one extra block. At least one block
already fits, so the loss costs at most a factor of two. -/
theorem horizon_bounds {n L H : ℕ} (hl : 0 < L) (hh : 0 < H)
    (hfit : 32 * (L+1) * H + 1 ≤ n) :
    let N := (n-1) / (32 * (L+1))
    H ≤ N ∧ 32 * (L+1) * N + 1 ≤ n ∧ n ≤ 130 * L * N ∧
      2 * N * (4 * L + L) ≤ n := by
  let k := 32 * (L+1)
  let N := (n-1) / k
  have hk : 0 < k := by unfold k; omega
  change k * H + 1 ≤ n at hfit
  have hmin : H ≤ N := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  have hmax : k * N + 1 ≤ n := by
    have hs : k * N ≤ n-1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    omega
  refine ⟨hmin,hmax,?_,?_⟩
  · have hmod := Nat.mod_lt (n-1) hk
    have hdiv : (n-1)%k + k*N = n-1 := Nat.mod_add_div _ _
    calc
      n ≤ k * (N+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ 64 * L * (2*N) := Nat.mul_le_mul (by unfold k; omega) (by omega)
      _ = 128 * L * N := by ring
      _ ≤ 130 * L * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · calc
      2 * N * (4 * L + L) = 10 * L * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right _ (by unfold k; omega)
      _ ≤ n := by omega

theorem horizon_scale {n D W : ℕ} (hn : 1 ≤ n) (hw : 2 ≤ W)
    (hlog : Real.log n ≤ 1300 * (D:ℝ) * Real.log W) :
    (Real.log n / (1300 * Real.log W)) ^ (5/3:ℝ) ≤ (D:ℝ) ^ (5/3:ℝ) := by
  have hw' : 1 < (W : ℝ) := by exact_mod_cast hw
  have hp : 0 < 1300 * Real.log W := mul_pos (by norm_num) (Real.log_pos hw')
  have hn' : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  apply Real.rpow_le_rpow (div_nonneg hn' hp.le) _ (by norm_num)
  exact (div_le_iff₀ hp).mpr (hlog.trans_eq (by ring))

/-- The same parameters witness the coordinate, operation and scale bounds. -/
theorem choose_horizon {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W K ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 32 * (p.L+1) * p.N + 1 ≤ n ∧ n ≤ 130 * p.L * p.N ∧
      2 * p.N * (4 * p.L + p.L) ≤ n ∧
      Real.log n ≤ 1300 * (p.D:ℝ) * Real.log W ∧
      (Real.log n / (1300 * Real.log W)) ^ (5/3:ℝ) ≤ (p.D:ℝ) ^ (5/3:ℝ) := by
  have hw : 2 ≤ W := (le_self_pow₀ (by decide : 1 ≤ (2:ℕ))
    (by decide : 16384 ≠ (0:ℕ))).trans large
  have hk : 1 ≤ K := by decide
  obtain ⟨D,hd,hs,_,hf,hlog⟩ := choose_depth hw hk budget width
  have hL : 0 < 2*D := Nat.mul_pos (by decide) (hk.trans hd)
  have hH : 0 < steps (W^128) D := steps_pos (pow_pos (by omega) _) _
  obtain ⟨hmin,hmax,hfill,hops⟩ := horizon_bounds hL hH hs
  let p : Params := {
    W := W
    D := D
    large := large
    even := even
    wide := hw
    deep := hd
    fits := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hf
    N := (n-1) / (32 * (2*D+1))
    horizon := hmin }
  exact ⟨p,rfl,hmax,hfill,hops,hlog,horizon_scale ((side_pos W K).trans_le budget) hw hlog⟩

end RangeParity.Online
