import RangeParity.ReplayProgram

/-!
# A finite code for the first replay header

The receiver already knows a public input. A baseline message fixes the
query trees and fallback memory on valid histories. The remaining data are
a capped sample and one padded list per time slot. The reader reconstructs
even the publication flags beyond the final slot, without the true memory.
-/

noncomputable section
namespace RangeParity.FirstMask.ReplayData
open Finset

variable {k c : ℕ} (z : ReplayData k c)

/-- The null symbol of a halted run is never an entry. -/
def sampleDict (i : z.History) (S : Finset (Option z.Address)) (a : z.Address) :=
  if some a ∈ S then some (z.memory i a) else none

theorem sampleDict_card (i : z.History) (S : Finset (Option z.Address)) :
    (Encoding.support (z.sampleDict i S)).card ≤ S.card := by
  rw [← card_image_of_injective _ (Option.some_injective z.Address)]
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  simpa [sampleDict] using ha

/-- A publication includes the address even if the word is unchanged. -/
def pubDict (i : z.History) (j : ℕ) (a : z.Address) :=
  if (z.source i).published j a then some (z.memory i a) else none

private theorem threshold_pos {u : ℕ} (hu : 1 ≤ (u : ℝ) * z.H) : 0 < z.H := by
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg u) h
  linarith

theorem pubDict_card {u : ℕ} (hu : 1 ≤ (u : ℝ) * z.H) (i : z.History) (j : ℕ) :
    (Encoding.support (z.pubDict i j)).card ≤ u := by
  let E := z.source i
  let U := Encoding.support (z.pubDict i j)
  have hh (a : z.Address) (ha : a ∈ U) : z.H ≤ E.frequency j a := by
    have hx : E.published j a = true := by
      simpa [U, pubDict, E] using ha
    exact of_decide_eq_true hx
  have hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q := z.toCoupling.weights i
  have hn : (∑ q ∈ E.queries, E.weight q) ≤ 1 := (z.toCoupling.normalized i).le
  have hb := RangeParity.Mask.freq_total_le hμ hn (E.addr E.memory j) (U.image some)
  rw [sum_image (fun _ _ _ _ he => Option.some.inj he)] at hb
  have hcost : (U.card : ℝ) * z.H ≤ 1 := by
    calc
      _ = ∑ _a ∈ U, z.H := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ U, E.frequency j a := sum_le_sum hh
      _ ≤ 1 := hb
  exact Nat.cast_le.mp (le_of_mul_le_mul_right (hcost.trans hu) (z.threshold_pos hu))

theorem pubDict_tail {u : ℕ} (hu : 1 ≤ (u : ℝ) * z.H) (i : z.History)
    {j : ℕ} (hj : z.T ≤ j) : z.pubDict i j = fun _ => none := by
  let E := z.source i
  have hx (q : z.Query) : E.addr E.memory j q = none := by
    have hl : (Replay.run E.depth (E.tree q) E.memory).trace.length ≤ j :=
      (Replay.run_length_le _ _ _).trans hj
    rw [Overlay.Experiment.addr, Replay.Outcome.request, List.getElem?_eq_none hl]
    rfl
  funext a
  have hz : E.frequency j a = 0 := by
    simp [Overlay.Experiment.frequency, RangeParity.Mask.freq, hx]
  have hp : (z.source i).published j a = false := by
    change decide (z.H ≤ E.frequency j a) = false
    rw [hz, decide_eq_false (not_le.mpr (z.threshold_pos hu))]
  simp [pubDict, hp]

/-- The alphabet has one abort symbol shared by all rejected rows. -/
def headerSize (b u : ℕ) :=
  b * ((z.addresses * z.words + 1)^z.cap * ((z.addresses * z.words + 1)^u)^z.T) + 1

abbrev Payload (b u : ℕ) :=
  Option (Fin b × Encoding.Slots z.addresses z.words z.cap ×
    (Fin z.T → Encoding.Slots z.addresses z.words u))

def enumPayload (b u : ℕ) : z.Payload b u ≃ Fin (z.headerSize b u) :=
  Fintype.equivFinOfCardEq (by simp [Payload, Encoding.Slots, headerSize])

theorem headerSize_le {b u B r : ℕ} (hb : b ≤ 2^B)
    (he : z.addresses * z.words + 1 ≤ 2^r) :
    z.headerSize b u ≤ 2^(B + r*(z.cap + u*z.T) + 1) := by
  unfold headerSize
  rw [← pow_mul, ← pow_add]
  have h : b * (z.addresses * z.words + 1)^(z.cap + u*z.T) ≤
      2^(B + r*(z.cap + u*z.T)) := by
    rw [pow_add (2 : ℕ), pow_mul (2 : ℕ)]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_left he _)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h (Nat.one_le_pow _ _ (by decide))

/-- Total size after the second sample, with the same cap for each mask. -/
theorem messageSize_le {b u B r : ℕ} (hb : b ≤ 2^B)
    (he : z.addresses * z.words + 1 ≤ 2^r) :
    Encoding.size (Fin (z.headerSize b u)) z.addresses z.words z.cap ≤
      2^(B + r*(z.cap + u*z.T) + 1 + r*z.cap + 1) := by
  apply Encoding.size_le _ he
  rw [Fintype.card_fin]
  exact z.headerSize_le hb he

/-- The base code only supplies the fallback and the program, with no
condition on the decoder for invalid histories. -/
structure BaseCode {P : Type} (pub : z.experiment.X → P) (b : ℕ) where
  code : z.experiment.X → Fin b
  trees : P → Fin b → z.Query → Replay.Tree z.Address (Fin z.words) Bool
  base : P → Fin b → z.Address → Fin z.words
  trees_ok : ∀ x, z.valid (z.enumerate.symm x).1 = true →
    trees (pub x) (code x) = z.tree (z.enumerate.symm x).1
  base_ok : ∀ x, z.valid (z.enumerate.symm x).1 = true →
    base (pub x) (code x) = z.fallback (z.enumerate.symm x).1

/-- All the fields used by the local interpreter are read from two kinds
of dictionaries, the base decoder and the fixed public parameters. -/
def reconstruct (t : z.Query → Replay.Tree z.Address (Fin z.words) Bool)
    (f : z.Address → Fin z.words)
    (sd : z.Address → Option (Fin z.words)) (pd : ℕ → z.Address → Option (Fin z.words)) :
    ReplayProgram.Header z.Address (Fin z.words) z.Query where
  queries := univ
  weight := fun _ => (Fintype.card z.Query : ℝ)⁻¹
  depth := z.T
  tree := t
  base := f
  first a := (sd a).getD (f a)
  published j a := (pd j a).isSome
  word j a := (pd j a).getD (f a)
  threshold := z.τ

theorem reconstruct_dict (i : z.History) (S : Finset (Option z.Address)) :
    z.reconstruct (z.tree i) (z.fallback i) (z.sampleDict i S) (z.pubDict i) =
      ReplayProgram.disclose (z.source i) z.τ S := by
  have hf : (fun a => (z.sampleDict i S a).getD (z.fallback i a)) =
      (z.source i).sample S := by
    funext a
    by_cases ha : some a ∈ S <;>
      simp [sampleDict, Overlay.Experiment.sample, Replay.overlay, Overlay.bits, ha] <;> rfl
  have hp : (fun j a => (z.pubDict i j a).isSome) = (z.source i).published := by
    funext j a
    cases ha : (z.source i).published j a <;> simp [pubDict, ha]
  have hw : (fun j a => (z.pubDict i j a).getD (z.fallback i a)) =
      (fun j a => if (z.source i).published j a then (z.source i).memory a
        else (z.source i).fallback a) := by
    funext j a
    cases ha : (z.source i).published j a <;> simp [pubDict, ha] <;> rfl
  unfold reconstruct ReplayProgram.disclose
  rw [hf, hp, hw]
  rfl

namespace BaseCode
variable {z : ReplayData k c} {P : Type} {pub : z.experiment.X → P} {b : ℕ}
  (h : z.BaseCode pub b)

/-- The code carries the baseline only on active rows. -/
def header (u : ℕ) (x : z.experiment.X) : Fin (z.headerSize b u) :=
  let y := z.enumerate.symm x
  let S := z.sample y.1 y.2
  z.enumPayload b u <| if z.valid y.1 = true ∧ S.card ≤ z.cap then
    some (h.code x, Encoding.pack z.cap (z.sampleDict y.1 S),
      fun j => Encoding.pack u (z.pubDict y.1 j.val))
  else none

def reader (u : ℕ) (p : P) (n : Fin (z.headerSize b u)) :
    Option (ReplayProgram.Header z.Address (Fin z.words) z.Query) :=
  ((z.enumPayload b u).symm n).map fun msg =>
    z.reconstruct (h.trees p msg.1) (h.base p msg.1) (Encoding.unpack msg.2.1)
      (fun j => if hj : j < z.T then Encoding.unpack (msg.2.2 ⟨j,hj⟩) else fun _ => none)

theorem recover {u : ℕ} (hu : 1 ≤ (u : ℝ) * z.H) (x : z.experiment.X) :
    h.reader u (pub x) (h.header u x) = z.publicHeader x := by
  let y := z.enumerate.symm x
  let S := z.sample y.1 y.2
  have hpub : (fun j : ℕ => if _hj : j < z.T then
      Encoding.unpack (Encoding.pack u (z.pubDict y.1 j)) else fun _ => none) =
      z.pubDict y.1 := by
    funext j
    by_cases hj : j < z.T
    · exact (dif_pos hj).trans (Encoding.unpack_pack _ (z.pubDict_card hu _ _))
    · exact (dif_neg hj).trans (z.pubDict_tail hu _ (not_lt.mp hj)).symm
  simp only [reader, header, Equiv.symm_apply_apply, publicHeader]
  by_cases ha : z.valid y.1 = true ∧ S.card ≤ z.cap
  · rw [if_pos ha, if_pos ha, Option.map_some]
    rw [h.trees_ok x ha.1, h.base_ok x ha.1,
      Encoding.unpack_pack _ ((z.sampleDict_card y.1 S).trans ha.2), hpub]
    exact congrArg some (z.reconstruct_dict y.1 S)
  · rw [if_neg ha, if_neg ha]
    rfl

end BaseCode
end RangeParity.FirstMask.ReplayData
