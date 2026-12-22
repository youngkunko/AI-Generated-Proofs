import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Fixed-size messages for a capped dictionary

A header can include the prequery record and other public decisions.
The second component is either an overflow flag or at most cap pairs.
An empty dictionary is distinct from the overflow flag. No support set
or hidden label is given to the reader.
-/
noncomputable section
namespace RangeParity.Encoding
open Finset

variable {a w cap : ℕ} {H X : Type}

/-- Addresses with an actual supplied entry. -/
def support (d : Fin a → Option (Fin w)) : Finset (Fin a) :=
  univ.filter fun i => d i ≠ none

@[simp] theorem mem_support (d : Fin a → Option (Fin w)) (i : Fin a) :
    i ∈ support d ↔ d i ≠ none := by simp [support]

/-- Size of the message alphabet. An unused slot has one distinguished symbol. -/
def size (H : Type) [Fintype H] (a w cap : ℕ) :=
  Fintype.card H * ((a*w + 1)^cap + 1)

abbrev Slots (a w cap : ℕ) := Fin cap → Option (Fin a × Fin w)

/-- Fill the first slots by enumerating the active addresses once. -/
def pack (cap : ℕ) (d : Fin a → Option (Fin w)) : Slots a w cap :=
  fun i =>
    if h : i.val < Fintype.card ↥(support d) then
      let x := ((Fintype.equivFin ↥(support d)).symm ⟨i.val,h⟩).val
      (d x).map (fun y => (x,y))
    else none

private theorem sound (d : Fin a → Option (Fin w)) {i : Fin cap} {x : Fin a} {y : Fin w}
    (h : pack cap d i = some (x,y)) : d x = some y := by
  unfold pack at h
  split at h
  · rename_i hlt
    let x' := ((Fintype.equivFin ↥(support d)).symm ⟨i.val,hlt⟩).val
    change (d x').map (fun y => (x',y)) = some (x,y) at h
    cases hw : d x' with
    | none => simp [hw] at h
    | some z =>
      simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2, hw]
  · contradiction

private theorem complete (d : Fin a → Option (Fin w)) (hc : (support d).card ≤ cap)
    {x : Fin a} {y : Fin w} (h : d x = some y) :
    ∃ i, pack cap d i = some (x,y) := by
  let u : ↥(support d) := ⟨x,(mem_support d x).mpr (by simp [h])⟩
  let j := Fintype.equivFin ↥(support d) u
  have hj : j.val < cap := lt_of_lt_of_le j.isLt (by simpa only [Fintype.card_coe] using hc)
  refine ⟨⟨j.val,hj⟩,?_⟩
  rw [pack, dif_pos j.isLt]
  have he : (Fintype.equivFin ↥(support d)).symm ⟨j.val,j.isLt⟩ = u :=
    (Fintype.equivFin ↥(support d)).symm_apply_apply u
  simp only [he, u, h, Option.map_some]

/-- On an arbitrary malformed message choose one advertised entry for each
address. For a genuine message every such choice is the original word. -/
def unpack (s : Slots a w cap) (x : Fin a) : Option (Fin w) :=
  if h : ∃ y, ∃ i, s i = some (x,y) then some h.choose else none

theorem unpack_pack (d : Fin a → Option (Fin w)) (hc : (support d).card ≤ cap) :
    unpack (pack cap d) = d := by
  funext x
  rw [unpack]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h.choose_spec
    exact (sound d hi).symm
  · rename_i h
    cases hd : d x with
    | none => rfl
    | some y => exact (h ⟨y,complete d hc hd⟩).elim

variable [Fintype H]

/-- The enumeration is fixed once for all labels. -/
def alphabet (H : Type) [Fintype H] (a w cap : ℕ) :
    (H × Option (Slots a w cap)) ≃ Fin (size H a w cap) :=
  Fintype.equivFinOfCardEq (by simp [Slots, size])

/-- Send the complete header and a single capped dictionary. Only the encoder
takes a label. No hypothesis requires labels to be equiprobable. -/
theorem encode (cap : ℕ) (msg : X → H × Option (Fin a → Option (Fin w)))
    (h : ∀ x d, (msg x).2 = some d → (support d).card ≤ cap) :
    ∃ code : X → Fin (size H a w cap),
    ∃ read : Fin (size H a w cap) → H × Option (Fin a → Option (Fin w)),
    ∀ x, read (code x) = msg x := by
  let e := alphabet H a w cap
  refine ⟨fun x => e ((msg x).1, (msg x).2.map (pack cap)),
    fun i => ((e.symm i).1, (e.symm i).2.map unpack), ?_⟩
  intro x
  simp only [Equiv.symm_apply_apply]
  refine Prod.ext rfl ?_
  change ((msg x).2.map (pack cap)).map unpack = (msg x).2
  cases hd : (msg x).2 with
  | none => rfl
  | some d => simp only [Option.map_some, unpack_pack d (h x d hd)]

/-- A b-bit header and r bits per padded slot require one more bit for overflow. -/
theorem size_le {b r : ℕ} (hH : Fintype.card H ≤ 2^b) (hp : a*w+1 ≤ 2^r) :
    size H a w cap ≤ 2^(b+r*cap+1) := by
  have ht : (a*w+1)^cap ≤ 2^(r*cap) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp cap
  have hpos : 1 ≤ 2^(r*cap) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^b * (2^(r*cap) + 2^(r*cap)) := Nat.mul_le_mul hH (Nat.add_le_add ht hpos)
    _ = _ := by rw [← Nat.mul_two, ← Nat.mul_assoc, ← pow_add, ← pow_succ]

end RangeParity.Encoding
