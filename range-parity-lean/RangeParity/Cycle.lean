import RangeParity.MaskScale
import RangeParity.RankCompression
import RangeParity.ReplayProgram
import RangeParity.Witness

/-!
# One finite butterfly epoch

This is the input format for a compressed read-only query against a full
memory and a fallback. Each history has a uniform block of hidden labels.
The prefix may interleave deposits in any order allowed by the schedule.
There are no mask, branch, correlation or approximation hypotheses.
-/
noncomputable section
namespace RangeParity
open Finset ExposureDigits Geometry FirstMask

structure Cycle (d : ℕ) where
  W : ℕ
  ℓ : ℕ
  large : 2^16384 ≤ W
  even : Even W
  depth : 8192 ≤ d
  hd : d ≤ ℓ
  hB : 0 < W^128
  histories : ℕ
  queries : ℕ
  pub : ℕ
  addresses : ℕ
  words : ℕ
  pairSize : addresses * words + 1 ≤ 2^(W^2)
  coords : Fin (queries+1) ≃ Query ℓ (W^128)
  split : Fin (histories+1) ≃ Fin (pub+1) × (Fin (d * (W^128)^d * W^128) → Bool)
  schedule : List Deposit
  deposits : Fin (histories+1) → List Deposit
  outside : Fin (pub+1) → List Deposit
  matchesPrefix : ∀ i, RankCompression.Matches schedule (deposits i)
  cycle : ∀ i, (deposits i).Perm
    (allEdges (W^128) d (cycleLabels hB (edgeAlphabet d (W^128)) (split i).2) ++
      outside (split i).1)
  valid : Fin (histories+1) → Bool
  tree : Fin (histories+1) → Fin (queries+1) → Replay.Tree (Fin addresses) (Fin words) Bool
  readOnly : ∀ i q, ReplayProgram.ReadOnly (tree i q)
  memory : Fin (histories+1) → Fin addresses → Fin words
  fallback : Fin (histories+1) → Fin addresses → Fin words
  changes : ∀ i, (univ.filter fun a => memory i a ≠ fallback i a).card ≤
    d * (W^128)^d * W^128 * W^5

namespace Cycle
variable {d : ℕ} (u : Cycle d)
abbrev k := (u.W^128)^d
abbrev History := Fin (u.histories+1)
abbrev Q := Fin (u.queries+1)
abbrev Public := Fin (u.pub+1)
abbrev bits := d*u.k*u.W^128
set_option exponentiation.threshold 16384 in
theorem wide : 4 ≤ u.W := Nat.le_trans (by decide : 4 ≤ (2:ℕ)^16384) u.large
theorem wp : 0 < u.W := lt_of_lt_of_le (by decide : 0 < 4) u.wide
theorem kp : 0 < u.k := pow_pos u.hB _
include u in
theorem dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 8192) u.depth
set_option exponentiation.threshold 16384 in
theorem bigBatch : 16 ≤ u.k := by
  have hw : 16 ≤ u.W := Nat.le_trans (by decide : 16 ≤ (2:ℕ)^16384) u.large
  exact hw.trans ((le_self_pow₀ (by omega : 1 ≤ u.W) (by decide : 128 ≠ (0:ℕ))).trans
    (le_self_pow₀ u.hB u.dp.ne'))
theorem digits : u.W^16 - 2 + 1 + 1 = u.W^16 := by
  have h := Nat.pow_le_pow_left u.wide 16
  omega

def target (i : u.History) (q : u.Q) :=
  dominanceParity
    (RankCompression.query (u.W^128) u.ℓ u.schedule (coordinates (u.coords q)))
    (RankCompression.stream (u.W^128) u.ℓ u.schedule (u.deposits i))

def outsideBit (p : u.Public) (q : u.Q) :=
  pathParity (u.W^128) u.ℓ (coordinates (u.coords q)) (u.outside p)

theorem answer (i : u.History) (q : u.Q) :
    u.target i q = (u.outsideBit (u.split i).1 q ^^
      hidden u.hd (edgeAlphabet d (u.W^128)) (u.split i).2 (u.coords q)) := by
  unfold target outsideBit
  rw [(RankCompression.compressed_dominance u.hB u.ℓ (u.matchesPrefix i)
    (coordinates (u.coords q))).2.2.2.2, pathParity_perm _ _ _ (u.cycle i),
    pathParity_append, allEdges_lookup u.hB u.hd (valid_coordinates _),
    lookup_hidden u.hB u.hd, Bool.xor_comm]

abbrev perSlot := d*u.k*u.W^120
abbrev cap := d*u.k*u.W^122
def replay (v : ℕ) : ReplayData u.k (v^2) where
  histories := u.histories
  queries := u.queries
  addresses := u.addresses
  words := u.words
  digits := u.W^16 - 2
  depth := d
  vertices := u.k
  vertex t q := vertexAlphabet d (u.W^128) (vertex u.hd t (u.coords q))
  fibers := fibers u.hd u.coords (vertexAlphabet d (u.W^128))
  valid := u.valid
  short _ _ := true
  target := u.target
  tree := u.tree
  memory := u.memory
  fallback := u.fallback
  T := u.W^2
  H := (u.perSlot : ℝ)⁻¹
  s := (u.bits : ℝ)*u.W
  U := u.W
  cap := u.cap
  hs := by
    have := u.wp
    have := u.kp
    have := u.dp
    unfold bits
    positivity
  hU := by exact_mod_cast (show 2 ≤ u.W from le_trans (by decide) u.wide)
  time := by rw [Nat.cast_pow]
  maxChanges := u.bits*u.W^5
  size := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← pow_succ']
  supportBound := u.changes
  room := CompiledMask.epoch_room (digits := u.W^16-2+1) u.wide u.digits u.kp le_rfl u.dp

variable (v : ℕ)
abbrev Coin := u.Public × (u.replay v).Seed
abbrev X := (u.replay v).experiment.X

def reindex : u.X v ≃ Fin (Fintype.card (u.Coin v)-1+1) × (Fin u.bits → Bool) where
  toFun x :=
    let y := (u.replay v).enumerate.symm x
    (enum (u.Coin v) ((u.split y.1).1, y.2), (u.split y.1).2)
  invFun r :=
    let y := (enum (u.Coin v)).symm r.1
    (u.replay v).enumerate (u.split.symm (y.1, r.2), y.2)
  left_inv := by intro x; simp
  right_inv := by intro r; simp

def outsideAt (a : Fin (Fintype.card (u.Coin v)-1+1)) :=
  u.outsideBit ((enum (u.Coin v)).symm a).1

theorem hidden_target (x : u.X v) (q : u.Q) :
    (u.replay v).experiment.target x q =
    (u.outsideAt v (u.reindex v x).1 q ^^
      hidden u.hd (edgeAlphabet d (u.W^128)) (u.reindex v x).2 (u.coords q)) := by
  dsimp [outsideAt, reindex]
  rw [Equiv.symm_apply_apply]
  exact u.answer _ _

theorem heavy : 1 ≤ (u.perSlot : ℝ) * (u.replay v).H := by
  have h : 0 < u.perSlot := Nat.mul_pos (Nat.mul_pos u.dp u.kp) (pow_pos u.wp _)
  exact (mul_inv_cancel₀ (by positivity : (u.perSlot:ℝ) ≠ 0)).symm.le

abbrev baseBits := d*u.k*u.W^124

theorem messageBits :
    u.baseBits + u.W^2 * (u.cap + u.perSlot * u.W^2) + 1 + u.W^2 * u.cap + 1 ≤
      d * (u.W^126 * u.k) := by
  have p : 0 < u.baseBits := Nat.mul_pos (Nat.mul_pos u.dp u.kp) (pow_pos u.wp _)
  have pow : 6 ≤ u.W^2 := le_trans (by decide : 6 ≤ (4:ℕ)^2) (Nat.pow_le_pow_left u.wide _)
  have e : u.perSlot * u.W^2 = u.cap := by unfold perSlot cap; ring
  have f : u.W^2 * u.cap = u.baseBits := by unfold cap baseBits; ring
  have g : d * (u.W^126 * u.k) = u.baseBits * u.W^2 := by unfold baseBits; ring
  rw [e, mul_add, f, g]
  exact le_trans (by omega : _ ≤ u.baseBits*6) (Nat.mul_le_mul_left _ pow)

end Cycle
end RangeParity
