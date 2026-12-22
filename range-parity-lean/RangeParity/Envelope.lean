import RangeParity.Repeats
import Mathlib.Data.Real.Basic

/-! A finite moment estimate for the large-repeat event. -/
namespace RangeParity.Envelope
open Finset

set_option exponentiation.threshold 16384 in
/-- The threshold pays for the number of summands, the union over subsets,
and the desired power of W. -/
private theorem pay {m W Vn p : ℕ} (hm : m ≤ 2 ^ Vn)
    (hW : 2 ^ 16384 ≤ W) (hp : 8192 * p ≤ Vn) :
    m * 2 ^ Vn * W ^ p ≤ W ^ Repeats.cutoff Vn := by
  let r := Repeats.cutoff Vn
  have hr : Vn ≤ 4096 * r := by clear hW; unfold r Repeats.cutoff; omega
  have hpr : p ≤ r := by clear hW; omega
  have hpow : Vn + Vn ≤ 16384 * (r - p) := by clear hW; omega
  calc
    _ ≤ (2 ^ Vn * 2 ^ Vn) * W ^ p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = 2 ^ (Vn + Vn) * W ^ p := by rw [Nat.pow_add]
    _ ≤ 2 ^ (16384 * (r - p)) * W ^ p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hpow)
    _ = (2 ^ 16384) ^ (r - p) * W ^ p := by rw [Nat.pow_mul 2 16384 (r - p)]
    _ ≤ W ^ (r - p) * W ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW _)
    _ = W ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hpr]

/-- Uniform probability of the large-repeat event, multiplied by m summands
and the target amplification W^p. No independence of the visits is required. -/
theorem bound {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {Vn a b m W p : ℕ}
    (bad : Ω → Finset (Fin Vn))
    (hbranch : Repeats.BranchBound univ univ bad a b)
    (hm : m ≤ 2 ^ Vn) (hb : 0 < b) (ha : a * W ≤ b)
    (hW : 2 ^ 16384 ≤ W) (hp : 8192 * p ≤ Vn) :
    (m : ℝ) * ((Fintype.card Ω : ℝ)⁻¹ *
      ↑((univ.filter fun y => Repeats.cutoff Vn ≤ (bad y).card).card)) * (W : ℝ)^p ≤ 1 := by
  let r := Repeats.cutoff Vn
  let C := (univ.filter fun y => r ≤ (bad y).card).card
  let N := Fintype.card Ω
  have hu : C * b^r ≤ 2^Vn * (N * a^r) := by
    have hf := Repeats.adaptive_union_bound univ univ bad a b r hbranch
      (fun _ _ => subset_univ _)
    have he := hf.trans (Nat.mul_le_mul_right _
      (Repeats.choose_le_powerset (univ : Finset (Fin Vn)) r))
    simpa only [Finset.card_univ, Fintype.card_fin] using he
  have hc : m * C * W^p ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^r)
    calc
      _ = m * (C * b ^ r) * W ^ p := by rw [Nat.mul_right_comm (m * C), Nat.mul_assoc m C]
      _ ≤ m * (2^Vn * (N * a^r)) * W^p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = (m * 2^Vn * W^p) * (N * a^r) := by ac_rfl
      _ ≤ W^r * (N * a^r) := Nat.mul_le_mul_right _ (pay hm hW hp)
      _ = N * (a * W)^r := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ N * b^r := Nat.mul_le_mul_left N (Nat.pow_le_pow_left ha _)
  have hc' : (m : ℝ) * C * (W : ℝ)^p ≤ (N : ℝ) := by exact_mod_cast hc
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change (m : ℝ) * ((N : ℝ)⁻¹ * (C : ℝ)) * (W : ℝ)^p ≤ 1
  calc
    _ = (N : ℝ)⁻¹ * ((m : ℝ) * C * (W : ℝ)^p) := by ac_rfl
    _ ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hN.le)
    _ = 1 := inv_mul_cancel₀ hN.ne'

end RangeParity.Envelope
