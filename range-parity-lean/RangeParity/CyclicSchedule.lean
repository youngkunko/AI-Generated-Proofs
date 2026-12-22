import RangeParity.RankCompression

/-!
# Cyclic updates and a uniform hidden cycle

The update at depth d in round t uses position t modulo the edge count.
All round intervals in this file are half open.
-/
noncomputable section
namespace RangeParity.CyclicSchedule
open Geometry ExposureDigits

variable {B N ℓ d b : ℕ}

/-- Every depth uses the same public enumeration as the geometric reduction. -/
def plain (B d : ℕ) := allEdges B d (fun _ _ _ => false)

theorem plain_length (B d : ℕ) : (plain B d).length = d * B ^ d * B := by
  rw [plain, allEdges_length, pow_succ, Nat.mul_assoc]

private theorem positive (hB : 0 < B) (hd : 0 < d) : 0 < (plain B d).length := by
  rw [plain_length]
  exact Nat.mul_pos (Nat.mul_pos hd (pow_pos hB d)) hB

private def code (hB : 0 < B) (hd : 0 < d) (z : Deposit) :
    Fin (d * B ^ d * B) :=
  if hj : z.layer - 1 < d then
    edgeAlphabet d B (unpack hB ⟨z.layer - 1, hj⟩ z.src z.dst)
  else ⟨0, Nat.mul_pos (Nat.mul_pos hd (pow_pos hB d)) hB⟩

private theorem code_surjective (hB : 0 < B) (hd : 0 < d) :
    Function.Surjective (fun i => code hB hd ((plain B d).get i)) := by
  intro a
  obtain ⟨⟨⟨t,w⟩,v⟩,rfl⟩ := (edgeAlphabet d B).surjective a
  let q : Query d B := (fun j => w j.rev, fun j => if j < t then w j else v)
  have he : edge (le_refl d) t q = ((t,w),v) := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext j
      by_cases hj : j < t <;> simp [edge, vertex, q, hj]
    · simp [edge,q]
  let z : Deposit := ⟨d,t.val+1,value q.1 (d-t.val),value q.2 (t.val+1),false⟩
  have hm : z ∈ plain B d := by
    refine List.mem_flatMap.mpr ⟨t.val, List.mem_range.mpr t.isLt, ?_⟩
    refine List.mem_flatMap.mpr ⟨value q.1 (d-t.val), List.mem_range.mpr ?_, ?_⟩
    · rw [Nat.add_sub_add_right]
      exact value_lt q.1 (Nat.sub_le _ _)
    · exact List.mem_map.mpr ⟨_, List.mem_range.mpr (value_lt q.2 t.isLt), rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i, ?_⟩
  dsimp only
  rw [hi]
  simp only [code, z, Nat.add_sub_cancel, dif_pos t.isLt]
  rw [unpack_value hB (le_refl d), he]

/-- Edge labels can be indexed by the canonical digit alphabet without
losing or duplicating any random bit. -/
def numbering (hB : 0 < B) (hd : 0 < d) :
    Fin (plain B d).length ≃ Fin (d * B ^ d * B) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨code_surjective hB hd, by simp [plain_length]⟩)

private theorem decorated (hB : 0 < B) (hd : 0 < d) (X : Fin (d*B^d*B) → Bool) :
    (plain B d).map (fun z => { z with bit := X (code hB hd z) }) =
    allEdges B d (cycleLabels hB (edgeAlphabet d B) X) := by
  unfold plain allEdges
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  simp [layerEdges,List.map_flatMap, Function.comp_def, code, cycleLabels, hj']

/-- Shift from the local offset in a window to the public cycle index. -/
private def shift (a : ℕ) {s : ℕ} (hs : 0 < s) : Fin s ≃ Fin s :=
  Equiv.ofBijective (fun i => ⟨(a+i.val) % s, Nat.mod_lt _ hs⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Fin.ext ((Nat.ModEq.add_left_cancel' a (Fin.ext_iff.mp h)).eq_of_lt_of_lt
        i.isLt j.isLt), rfl⟩)

/-- A distinct independent bit in every round and at every depth. -/
abbrev Bits (N ℓ : ℕ) := Fin N × Fin ℓ → Bool

private abbrev Slot (ℓ : ℕ) := ℕ × Fin ℓ

private def slots (ℓ b : ℕ) : List (Slot ℓ) :=
  (List.range b).flatMap fun j => (List.finRange ℓ).map fun k => (j,k)

private theorem mem_slots (t : Slot ℓ) : t ∈ slots ℓ b ↔ t.1 < b := by
  rcases t with ⟨j,k⟩
  simp [slots, List.mem_finRange]

private theorem nodup_slots (ℓ b : ℕ) : (slots ℓ b).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => List.Nodup.map (fun i k h => (Prod.mk.inj h).2)
    (List.nodup_finRange ℓ), ?_⟩
  apply List.Pairwise.imp _ (List.nodup_range (n := b))
  intro x y h
  apply List.disjoint_left.mpr
  intro a ha hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, he⟩ := List.mem_map.mp hb
  exact h (Prod.mk.inj he.symm).1

private def label (X : Bits N ℓ) (t : Slot ℓ) : Bool :=
  if h : t.1 < N then X (⟨t.1,h⟩, t.2) else false

private def update (hB : 0 < B) (X : Bits N ℓ) (t : Slot ℓ) : Deposit :=
  let d := t.2.val + 1
  let z := (plain B d).get ⟨t.1 % (plain B d).length,
    Nat.mod_lt _ (positive hB (Nat.succ_pos _))⟩
  { z with bit := label X t }

/-- One deposit at every depth, in increasing depth order. -/
def round (hB : 0 < B) (X : Bits N ℓ) (j : ℕ) : List Deposit :=
  (List.finRange ℓ).map (fun k => update hB X (j,k))

def stream (hB : 0 < B) (X : Bits N ℓ) (b : ℕ) : List Deposit :=
  (List.range b).flatMap (round hB X)

/-- The rank dictionary is computed from the public stream with zero bits. -/
def schedule (hB : 0 < B) (N ℓ : ℕ) :=
  stream hB (fun _ : Fin N × Fin ℓ => false) N

@[simp] theorem round_length (hB : 0 < B) (X : Bits N ℓ) (j : ℕ) :
    (round hB X j).length = ℓ := by simp [round]

@[simp] theorem stream_length (hB : 0 < B) (X : Bits N ℓ) (b : ℕ) :
    (stream hB X b).length = b * ℓ := by
  induction b with
  | zero => simp [stream]
  | succ b ih =>
    unfold stream at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]
    simp

@[simp] theorem schedule_length (hB : 0 < B) (N ℓ : ℕ) :
    (schedule hB N ℓ).length = N * ℓ := stream_length _ _ _

theorem stream_prefix (hB : 0 < B) (X : Bits N ℓ) {a b : ℕ} (h : a ≤ b) :
    List.IsPrefix (stream hB X a) (stream hB X b) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold stream
  rw [List.range_add, List.flatMap_append]
  exact ⟨_, rfl⟩

private theorem as_map (hB : 0 < B) (X : Bits N ℓ) (b : ℕ) :
    stream hB X b = (slots ℓ b).map (update hB X) := by
  simp only [stream, slots, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

theorem stream_matches (hB : 0 < B) (X : Bits N ℓ) {b : ℕ} (hb : b ≤ N) :
    RankCompression.Matches (schedule hB N ℓ) (stream hB X b) := by
  have he : RankCompression.paint false (stream hB X N) =
      RankCompression.paint false (schedule hB N ℓ) := by
    simp only [schedule, RankCompression.paint, as_map, List.map_map, Function.comp_def, update]
  unfold RankCompression.Matches
  rw [← he]
  exact List.IsPrefix.map _ (stream_prefix hB X hb)

theorem round_valid (hB : 0 < B) (X : Bits N ℓ) {j : ℕ}
    {z : Deposit} (hz : z ∈ round hB X j) : z.Valid B ℓ := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  have hv := allEdges_valid (show k.val+1 ≤ ℓ from k.isLt)
    (List.get_mem (plain B (k.val+1)) ⟨j % (plain B (k.val+1)).length,
      Nat.mod_lt _ (positive hB (Nat.succ_pos _))⟩)
  exact hv

theorem stream_valid (hB : 0 < B) (X : Bits N ℓ) {b : ℕ}
    {z : Deposit} (hz : z ∈ stream hB X b) : z.Valid B ℓ := by
  obtain ⟨_,_,hj⟩ := List.mem_flatMap.mp hz
  exact round_valid hB X hj

/-- Window for the labels of depth d. Other depths still receive one
deposit in each of its rounds. -/
structure Window (B N ℓ d : ℕ) where
  start : ℕ
  hd : 0 < d
  hℓ : d ≤ ℓ
  fit : start + d * B ^ d * B ≤ N

namespace Window
variable (W : Window B N ℓ d)

/-- The outside alphabet is independent of the start of the window. -/
abbrev Outside (_W : Window B N ℓ d) := Fin (N*ℓ - d*B^d*B)

private def owner : Fin ℓ := ⟨d-1, by have := W.hd; have := W.hℓ; omega⟩

private theorem owner_val : W.owner.val + 1 = d := Nat.sub_add_cancel W.hd

private def place (hB : 0 < B) (i : Fin (plain B d).length) : Fin N × Fin ℓ :=
  let t := (shift W.start (positive hB W.hd)).symm i
  (⟨W.start+t.val, by
    have h := lt_of_lt_of_eq t.isLt (plain_length B d)
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) W.fit⟩, W.owner)

private theorem place_injective (hB : 0 < B) : Function.Injective (W.place hB) := by
  intro i j h
  apply (shift W.start (positive hB W.hd)).symm.injective
  exact Fin.ext (Nat.add_left_cancel (congrArg (fun z => z.1.val) h))

private def partition (hB : 0 < B) :
    (Fin (plain B d).length ⊕ W.Outside) ≃ (Fin N × Fin ℓ) := by
  classical
  let p := Set.range (W.place hB)
  let e : Fin (plain B d).length ≃ p := Equiv.ofInjective _ (W.place_injective hB)
  let f : (↥(pᶜ : Set (Fin N × Fin ℓ))) ≃ W.Outside :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_compl_set, ← Fintype.card_congr e]
      simp [plain_length])
  exact (Equiv.sumCongr e f.symm).trans (Equiv.sumCompl (· ∈ p))

private theorem partition_inl (hB : 0 < B) (i : Fin (plain B d).length) :
    W.partition hB (.inl i) = W.place hB i := rfl

/-- This bijection reindexes the *whole* uniform table. There is no
conditioning on the values of labels or on the execution. -/
def split (hB : 0 < B) :
    Bits N ℓ ≃ (W.Outside → Bool) × (Fin (d * B ^ d * B) → Bool) :=
  (Equiv.arrowCongr (W.partition hB).symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (numbering hB W.hd) (Equiv.refl _)))))

private theorem hidden_bit (hB : 0 < B) (O : W.Outside → Bool) (X : Fin (d*B^d*B) → Bool)
    (i : Fin (plain B d).length) :
    (W.split hB).symm (O,X) (W.place hB i) = X (numbering hB W.hd i) := by
  rw [← W.partition_inl]
  change Sum.elim (fun j => X (numbering hB W.hd j)) O
    ((W.partition hB).symm (W.partition hB (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem other_bit (hB : 0 < B) (O : W.Outside → Bool) (X Y : Fin (d*B^d*B) → Bool)
    {p : Fin N × Fin ℓ} (hp : ∀ i, W.place hB i ≠ p) :
    (W.split hB).symm (O,X) p = (W.split hB).symm (O,Y) p := by
  obtain ⟨i|j,rfl⟩ := (W.partition hB).surjective p
  · exact (hp i (W.partition_inl hB i).symm).elim
  · change Sum.elim (fun j => X (numbering hB W.hd j)) O
      ((W.partition hB).symm (W.partition hB (.inr j))) =
      Sum.elim (fun j => Y (numbering hB W.hd j)) O
      ((W.partition hB).symm (W.partition hB (.inr j)))
    rw [Equiv.symm_apply_apply]
    rfl

private def slot (hB : 0 < B) (i : Fin (plain B d).length) : Slot ℓ :=
  ((W.place hB i).1.val,(W.place hB i).2)

private theorem slot_injective (hB : 0 < B) : Function.Injective (W.slot hB) :=
  fun _ _ h => W.place_injective hB
    (Prod.ext (Fin.ext (congrArg Prod.fst h)) rfl)

private theorem slot_mem (hB : 0 < B) (i : Fin (plain B d).length) :
    W.start ≤ (W.slot hB i).1 ∧ (W.slot hB i).1 < W.start + d * B^d * B := by
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left
    (lt_of_lt_of_eq ((shift W.start (positive hB W.hd)).symm i).isLt
      (plain_length B d)) _⟩

private theorem update_outside (hB : 0 < B) (O : W.Outside → Bool)
    (X Y : Fin (d*B^d*B) → Bool) {t : Slot ℓ} (ht : ∀ i, W.slot hB i ≠ t) :
    update hB ((W.split hB).symm (O,X)) t = update hB ((W.split hB).symm (O,Y)) t := by
  have he : label ((W.split hB).symm (O,X)) t = label ((W.split hB).symm (O,Y)) t := by
    unfold label
    split
    · apply W.other_bit
      exact fun i h => ht i (congrArg (fun z => (z.1.val,z.2)) h)
    · rfl
  simp only [update, he]

/-- With outside data fixed, even the full transcript of deposits strictly
before the window is independent of the hidden cycle. -/
theorem before_round (hB : 0 < B) (O : W.Outside → Bool) (X Y : Fin (d*B^d*B) → Bool)
    {j : ℕ} (hj : j < W.start) :
    round hB ((W.split hB).symm (O,X)) j = round hB ((W.split hB).symm (O,Y)) j := by
  apply List.map_congr_left
  intro k _
  apply W.update_outside
  intro i h
  have hh := (W.slot_mem hB i).1
  rw [h] at hh
  exact hj.not_ge hh

theorem before (hB : 0 < B) (O : W.Outside → Bool) (X Y : Fin (d*B^d*B) → Bool) :
    stream hB ((W.split hB).symm (O,X)) W.start =
    stream hB ((W.split hB).symm (O,Y)) W.start := by
  exact List.flatMap_congr fun _ hj => W.before_round hB O X Y (List.mem_range.mp hj)

private def selected (hB : 0 < B) :=
  (List.finRange (plain B d).length).map (W.slot hB)

private def remaining (hB : 0 < B) (b : ℕ) :=
  (slots ℓ b).filter fun t => decide (t ∉ W.selected hB)

/-- All selected positions occur exactly once in the prefix. -/
private theorem slots_perm (hB : 0 < B) (hb : W.start + d * B^d * B ≤ b) :
    (slots ℓ b).Perm (W.selected hB ++ W.remaining hB b) := by
  have hn : (W.selected hB ++ W.remaining hB b).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.map (W.slot_injective hB)
      (List.nodup_finRange _), (nodup_slots ℓ b).filter _, ?_⟩
    intro a ha c hc he
    subst c
    exact (of_decide_eq_true (List.mem_filter.mp hc).2) ha
  apply (List.perm_ext_iff_of_nodup (nodup_slots ℓ b) hn).mpr
  intro t
  simp only [List.mem_append, remaining, List.mem_filter, decide_eq_true_eq]
  by_cases ht : t ∈ W.selected hB
  · have hm : t ∈ slots ℓ b := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact (mem_slots _).mpr (lt_of_lt_of_le (W.slot_mem hB i).2 hb)
    exact iff_of_true hm (.inl ht)
  · simp [ht]

private theorem hidden_label (hB : 0 < B) (O : W.Outside → Bool)
    (X : Fin (d*B^d*B) → Bool) (i : Fin (plain B d).length) :
    label ((W.split hB).symm (O,X)) (W.slot hB i) = X (numbering hB W.hd i) := by
  unfold label
  rw [dif_pos (show (W.slot hB i).1 < N from (W.place hB i).1.isLt)]
  exact W.hidden_bit hB O X i

private theorem indexed_shape (hB : 0 < B) (X : Bits N ℓ) (t : Slot ℓ)
    (hd : t.2.val + 1 = d) (hd0 : 0 < d) :
    update hB X t = { (plain B d).get ⟨t.1 % (plain B d).length,
        Nat.mod_lt _ (positive hB hd0)⟩ with bit := label X t } := by
  subst d
  rfl

private theorem hidden_update (hB : 0 < B) (O : W.Outside → Bool)
    (X : Fin (d*B^d*B) → Bool) (i : Fin (plain B d).length) :
    update hB ((W.split hB).symm (O,X)) (W.slot hB i) =
      { (plain B d).get i with bit := X (numbering hB W.hd i) } := by
  have hd : (W.slot hB i).2.val + 1 = d := W.owner_val
  rw [indexed_shape hB _ _ hd W.hd, W.hidden_label]
  have ht : (⟨(W.slot hB i).1 % (plain B d).length,
      Nat.mod_lt _ (positive hB W.hd)⟩ : Fin (plain B d).length) = i :=
    (shift W.start (positive hB W.hd)).apply_symm_apply i
  rw [ht]

private theorem hidden_cycle (hB : 0 < B) (O : W.Outside → Bool)
    (X : Fin (d*B^d*B) → Bool) :
    (W.selected hB).map (update hB ((W.split hB).symm (O,X))) =
      allEdges B d (cycleLabels hB (edgeAlphabet d B) X) := by
  rw [← decorated hB W.hd X, selected, List.map_map]
  let decorate := fun z : Deposit => { z with bit := X (code hB W.hd z) }
  calc
    _ = ((List.finRange (plain B d).length).map (plain B d).get).map decorate := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => W.hidden_update hB O X i
    _ = _ := by rw [← List.ofFn_eq_map, List.ofFn_get]

/-- The other deposits of the prefix, determined entirely by outside bits. -/
def rest (hB : 0 < B) (O : W.Outside → Bool) (b : ℕ) : List Deposit :=
  (W.remaining hB b).map (update hB ((W.split hB).symm (O,fun _ => false)))

/-- The label split and the cycle permutation hold simultaneously, for
every fixing of outside data and every value of the hidden label vector. -/
theorem perm (hB : 0 < B) (O : W.Outside → Bool) (X : Fin (d*B^d*B) → Bool)
    {b : ℕ} (hb : W.start + d * B^d * B ≤ b) :
    (stream hB ((W.split hB).symm (O,X)) b).Perm
      (allEdges B d (cycleLabels hB (edgeAlphabet d B) X) ++ W.rest hB O b) := by
  rw [as_map]
  have hp := (W.slots_perm hB hb).map (update hB ((W.split hB).symm (O,X)))
  rw [List.map_append, W.hidden_cycle] at hp
  have he : (W.remaining hB b).map (update hB ((W.split hB).symm (O,X))) =
      W.rest hB O b := by
    apply List.map_congr_left
    intro t ht
    apply W.update_outside
    intro i h
    exact (of_decide_eq_true (List.mem_filter.mp ht).2)
      (List.mem_map.mpr ⟨i,List.mem_finRange i,h⟩)
  rwa [he] at hp

end Window
end RangeParity.CyclicSchedule

