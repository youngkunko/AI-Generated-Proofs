import RangeParity.Cycle
import RangeParity.HeaderCode
import RangeParity.TrafficScale

/-! The baseline transmission consists of registers and differences from
the public pre-epoch memory. We use a fixed-width record for each pair. -/
noncomputable section
namespace RangeParity.Cycle
open Finset ExposureDigits FirstMask
variable {d : ℕ} (u : Cycle d)

structure Patch where
  before : u.Public → Fin u.addresses → Fin u.words
  stateBits : ℕ
  pairBits : ℕ
  limit : ℕ
  pair : u.addresses*u.words + 1 ≤ 2^pairBits
  size : stateBits + pairBits * limit ≤ u.baseBits
  state : u.History → Fin (2^stateBits)
  algorithm : u.Public → Fin (2^stateBits) → u.Q →
    Replay.Tree (Fin u.addresses) (Fin u.words) Bool
  same : ∀ i, u.valid i = true → algorithm (u.split i).1 (state i) = u.tree i
  later : ∀ i, u.valid i = true →
    (univ.filter fun a => u.fallback i a ≠ before (u.split i).1 a).card ≤ limit

namespace Patch
variable {u} (p : u.Patch)

abbrev sizeCode := 2^p.stateBits * (u.addresses * u.words + 1)^p.limit
theorem small : p.sizeCode ≤ 2^u.baseBits := by
  have h := Nat.pow_le_pow_left p.pair p.limit
  rw [← pow_mul] at h
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) p.size

def alphabet : (Fin (2^p.stateBits) × Encoding.Slots u.addresses u.words p.limit) ≃
    Fin p.sizeCode := Fintype.equivFinOfCardEq (by simp [sizeCode, Encoding.Slots])

def diff (i : u.History) (a : Fin u.addresses) :=
  if u.fallback i a = p.before (u.split i).1 a then none else some (u.fallback i a)
theorem sparse (i : u.History) (hi : u.valid i = true) :
    (Encoding.support (p.diff i)).card ≤ p.limit := by
  refine (card_le_card ?_).trans (p.later i hi)
  intro a ha
  simpa [diff] using ha

variable (v : ℕ)
def baseCode : (u.replay v).BaseCode (fun x => (u.reindex v x).1) p.sizeCode where
  code x :=
    let i := ((u.replay v).enumerate.symm x).1
    p.alphabet (p.state i, Encoding.pack p.limit (p.diff i))
  trees a msg := p.algorithm ((enum (u.Coin v)).symm a).1 (p.alphabet.symm msg).1
  base a msg j := (Encoding.unpack (p.alphabet.symm msg).2 j).getD
    (p.before ((enum (u.Coin v)).symm a).1 j)
  trees_ok := by
    intro x hx
    dsimp only [reindex, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact p.same _ hx
  base_ok := by
    intro x hx
    dsimp only [reindex, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Encoding.unpack_pack _ (p.sparse _ hx)]
    funext a
    let i := ((u.replay v).enumerate.symm x).1
    change (p.diff i a).getD (p.before (u.split i).1 a) = u.fallback i a
    unfold diff
    split <;> simp_all

def broadcast {D : ℕ} (depth : D ≤ d+1) (hv : v^3 ≤ u.W) :
    Broadcast (u.replay v).experiment D 4096 v where
  W := u.W
  ℓ := u.ℓ
  d := d
  bits := u.bits
  hd := u.hd
  large := u.large
  even := u.even
  depth := u.depth
  epochs := depth
  pub := Fintype.card (u.Coin v) - 1
  query := u.coords
  edges := edgeAlphabet d (u.W^128)
  split := u.reindex v
  outside := u.outsideAt v
  target := u.hidden_target v
  regular := regular_encoded u.hd u.coords (vertexAlphabet d (u.W^128))
  a := u.addresses
  w := u.words
  h := (u.replay v).headerSize p.sizeCode u.perSlot
  digits := u.W^16-2+1
  cap := u.cap
  header := (p.baseCode v).header u.perSlot
  dict := (u.replay v).mem
  play := (u.replay v).play ((p.baseCode v).reader u.perSlot) (u.outsideAt v)
  within := fun x flag q => (u.replay v).play_within _ _ x _ _
    ((p.baseCode v).recover (u.heavy v) x) flag q (u.readOnly _ _)
  run := fun x flag q => (u.replay v).play_ideal _ _ x _ _
    ((p.baseCode v).recover (u.heavy v) x) flag q (u.readOnly _ _)
  advice := ((u.replay v).messageSize_le (u := u.perSlot) p.small u.pairSize).trans
    (Nat.pow_le_pow_right (by decide) u.messageBits)
  scale := CompiledMask.amplitude_le _ _ u.wide u.digits
  room := fun x => CompiledMask.epoch_slack u.wide u.digits hv ((u.replay v).mem_card x) u.dp

end Patch

theorem size_eq : (u.bits : ℝ) = Traffic.epochSize u.W d := by
  unfold bits k Traffic.epochSize
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_assoc, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one]

theorem low_eq (v : ℕ) : (u.replay v).L = Traffic.low u.W d (v^2) := by
  rw [Traffic.low_eq, ← u.size_eq]
  have hp : (u.replay v).p = ((u.W:ℝ)^16)⁻¹ := by
    change (Fintype.card (Fin (u.W^16-2+2)) : ℝ)⁻¹ = _
    rw [Fintype.card_fin, show u.W^16-2+2 = u.W^16 from u.digits, Nat.cast_pow]
  unfold ReplayData.L ReplayData.τ
  rw [hp]
  rfl

theorem high_eq (v : ℕ) : (u.replay v).H = Traffic.high u.W d := by
  rw [Traffic.high, ← u.size_eq]
  change (u.perSlot : ℝ)⁻¹ = _
  have eq : u.bits = u.perSlot*u.W^8 := by unfold bits perSlot; ring
  have h : (u.W:ℝ)^8 ≠ 0 := pow_ne_zero _ (by exact_mod_cast u.wp.ne')
  rw [eq, Nat.cast_mul u.perSlot (u.W^8), Nat.cast_pow u.W 8, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul]

end RangeParity.Cycle
