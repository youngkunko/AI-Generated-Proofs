import RangeParity.CompiledMask
import RangeParity.QueryBatch
import RangeParity.Encoding
import RangeParity.ExposureDigits

/-! The rows split into public information and hidden bits. The input
specifies how to run one query with a full dictionary. The second message,
selector batches, signed decoder and its error are constructed here. -/
noncomputable section
namespace RangeParity
open Finset Moment Compile CompiledMask ExposureDigits

def enum (T : Type) [Fintype T] [Nonempty T] : T ≃ Fin (Fintype.card T - 1 + 1) :=
  Fintype.equivFinOfCardEq (by have := Fintype.card_pos (α := T); omega)

structure Broadcast {k : ℕ} (b : Experiment k) (D C v : ℕ) where
  W : ℕ
  ℓ : ℕ
  d : ℕ
  bits : ℕ
  hd : d ≤ ℓ
  large : 2^16384 ≤ W
  even : Even W
  depth : 8192 ≤ d
  epochs : D ≤ d+1
  pub : ℕ
  query : b.Q ≃ Query ℓ (W^128)
  edges : Edge d (W^128) ≃ Fin bits
  split : b.X ≃ Fin (pub+1) × (Fin bits → Bool)
  outside : Fin (pub+1) → b.Q → Bool
  target : ∀ x q, b.target x q =
    (outside (split x).1 q ^^ hidden hd edges (split x).2 (query q))
  regular : ∀ qs : b.Batch,
    Load.regular b.vertex qs = Load.regular (vertex hd) (query ∘ qs)
  a : ℕ
  w : ℕ
  h : ℕ
  digits : ℕ
  cap : ℕ
  header : b.X → Fin h
  dict : b.X → Fin a → Option (Fin w)
  play : Fin (pub+1) → Fin h → Bool → b.Q → Program (Fin a) (Fin w)
  within : ∀ x flag q, Program.Within (dict x) ((v^2)^2) (v^2)
    (play (split x).1 (header x) flag q)
  run : ∀ x flag q, ((play (split x).1 (header x) flag q).tree (dict x)).ideal =
    if b.returns x q then
      (if flag then Selector.sign (b.guess x q) * Selector.sign (outside (split x).1 q) else 1)
    else 0
  advice : Encoding.size (Fin h) a w cap ≤ 2^(d * (W^126 * k))
  scale : amplitude k v (Fintype.card (Fin (digits+1)) : ℝ)⁻¹ ≤ (W:ℝ)^(k*(C*v^3))
  room : ∀ x, let p := (Fintype.card (Fin (digits+1)) : ℝ)⁻¹
    amplitude k v p * ((1+p)^(Encoding.support (dict x)).card / 2^(cap+1)) ≤ tail k v

namespace Broadcast
variable {k D C v : ℕ} {b : Experiment k} (z : Broadcast b D C v)
abbrev Public := Fin (z.pub+1)
abbrev Labels := Fin z.bits → Bool
abbrev Seed := Fin z.a → Fin (z.digits+1)
abbrev Coin := z.Public × z.Seed
abbrev Msg := Fin z.h × Option (Fin z.a → Option (Fin z.w))
abbrev Code := Fin (Encoding.size (Fin z.h) z.a z.w z.cap)
def p : ℝ := (Fintype.card (Fin (z.digits+1)) : ℝ)⁻¹
def scaleFactor : ℝ := (z.W:ℝ)^(k*(C*v^3))
theorem hp : 0 < z.p := by unfold p; positivity
theorem prob : z.p ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Fin (z.digits+1)))
theorem positive : 0 < z.scaleFactor := by
  have : 0 < z.W := lt_of_lt_of_le (by positivity) z.large
  unfold scaleFactor
  positivity

def draw (x : b.X) (t : z.Seed) := Mask.draw 0 t (Encoding.support (z.dict x))
def message (x : b.X) (t : z.Seed) : z.Msg :=
  (z.header x, packet (z.dict x) z.cap (z.draw x t))

theorem enc (u : z.Coin) : ∃ code : z.Labels → z.Code, ∃ read : z.Code → z.Msg,
    ∀ l, read (code l) = z.message (z.split.symm (u.1,l)) u.2 := by
  apply Encoding.encode z.cap (fun l => z.message (z.split.symm (u.1,l)) u.2)
  intro l d hd
  let x := z.split.symm (u.1,l)
  change packet (z.dict x) z.cap (z.draw x u.2) = some d at hd
  unfold packet at hd
  split at hd
  · contradiction
  · rename_i h
    have hsub : Encoding.support d ⊆ z.draw x u.2 := by
      intro a ha
      have ha' := (mem_filter.mp ha).2
      rw [← Option.some.inj hd] at ha'
      by_contra hn
      exact ha' (by simp [MaskImplementation.restrict, hn])
    exact (card_le_card hsub).trans (le_of_not_gt h)

def code (u : z.Coin) := (z.enc u).choose
def read (u : z.Coin) := (z.enc u).choose_spec.choose
theorem recover (x : b.X) (t : z.Seed) :
    z.read ((z.split x).1,t) (z.code ((z.split x).1,t) (z.split x).2) = z.message x t := by
  have h := (z.enc ((z.split x).1,t)).choose_spec.choose_spec (z.split x).2
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

def batch (s : Finset (Fin k)) (u : z.Public) (h : Fin z.h) (qs : b.Batch) :=
  batchProgram b s (z.play u h) qs
def prog (s : Finset (Fin k)) (x : b.X) (qs : b.Batch) :=
  z.batch s (z.split x).1 (z.header x) qs
theorem budget (s : Finset (Fin k)) (x : b.X) (qs : b.Batch) :
    Program.Within (z.dict x) (N k v) (J k v) (z.prog s x qs) :=
  batchProgram_within b s _ qs _ v (z.within x)

def character (s : Finset (Fin k)) (x : b.X) (qs : b.Batch) :=
  chi (fun i => z.edges (chosen z.hd s (z.query ∘ qs) i)) (z.split x).2

theorem unit (s : Finset (Fin k)) (x : b.X) (qs : b.Batch) :
    |z.character s x qs| = 1 := by
  unfold character chi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold Moment.sign
  split <;> norm_num

theorem correct (s : Finset (Fin k)) (hs : ¬ Selector.small univ s)
    (x : b.X) (qs : b.Batch) (hr : Load.regular b.vertex qs = true) :
    ((z.prog s x qs).tree (z.dict x)).ideal * z.character s x qs = b.ideal s x qs := by
  unfold prog batch
  rw [batchProgram_ideal b s _ qs _ _ _ (z.run x)]
  unfold Experiment.ideal Experiment.eligible
  simp only [hr, Bool.true_and, decide_eq_true_eq, if_neg hs]
  split
  · exact correction z.hd z.edges s (z.query ∘ qs) (z.split x).2 _ _ _
      (fun j => z.target x (qs j))
  · exact zero_mul _

variable (F : FilterData k v) (s : Finset (Fin k)) (hs : ¬ Selector.small univ s)

def scaled (r : ℝ) := if |r| ≤ z.scaleFactor then r / z.scaleFactor else 0
theorem normalized (r : ℝ) : |z.scaled r| ≤ 1 := by
  unfold scaled
  split
  · rw [abs_div, abs_of_pos z.positive, div_le_iff₀ z.positive, one_mul]
    assumption
  · norm_num

def decode (u : z.Coin) (c : z.Code) (qs : b.Batch) :=
  if Load.regular b.vertex qs then
    z.scaled (F.read z.p (z.batch s u.1 (z.read u c).1 qs) (z.read u c).2)
  else 0

def batches := (enum b.Batch).symm.trans (Equiv.arrowCongr (Equiv.refl _) z.query)

def expose (hs : ¬ Selector.small univ s) (u : z.Coin) : Exposure k D 16384 :=
  frameAt z.hd z.batches z.edges s
    (by simpa [Selector.small] using hs) z.large z.even z.depth z.epochs z.advice
    (z.code u) (fun c y => z.decode F s u c ((enum b.Batch).symm y))
    (by
      intro c y
      simp only [decode]
      split
      · exact z.normalized _
      · norm_num)
    (by
      intro c y h
      change Load.regular (vertex z.hd) (z.query ∘ ((enum b.Batch).symm y)) = true
      rw [← z.regular]
      by_contra hn
      simp [decode, hn] at h)

def reindex : b.X × Fin (Fintype.card z.Seed - 1 + 1) ≃
    Fin (Fintype.card z.Coin - 1 + 1) × z.Labels where
  toFun y := (enum z.Coin ((z.split y.1).1, (enum z.Seed).symm y.2), (z.split y.1).2)
  invFun u := (z.split.symm (((enum z.Coin).symm u.1).1, u.2),
    enum z.Seed ((enum z.Coin).symm u.1).2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def present (hs : ¬ Selector.small univ s) : Presentation b.X b.Batch k D 16384 where
  tapes := Fintype.card z.Seed - 1
  publicSize := Fintype.card z.Coin - 1
  bits := z.bits
  split := z.reindex
  frame i := z.expose F s hs ((enum z.Coin).symm i)
  labels _ := Equiv.refl _
  queries _ := enum b.Batch

def sampleValue (x : b.X) (qs : b.Batch) (S : Finset (Fin z.a)) :=
  F.read z.p (z.prog s x qs) (packet (z.dict x) z.cap S)

theorem output (hk : 0 < k) (hv : 0 < v) (x : b.X) (qs : b.Batch) (t : z.Seed) :
    (z.present F s hs).output (C*v^3)
      ((z.present F s hs).split (x, enum z.Seed t)) qs =
    if Load.regular b.vertex qs then z.sampleValue F s x qs (z.draw x t) * z.character s x qs
    else 0 := by
  let u := (enum z.Coin).symm (enum z.Coin ((z.split x).1, (enum z.Seed).symm (enum z.Seed t)))
  let y := (enum b.Batch).symm (enum b.Batch qs)
  change z.scaleFactor * (z.decode F s u (z.code u (z.split x).2) y *
    z.character s x y) = _
  dsimp only [u, y]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold decode
  rw [z.recover]
  split
  · change z.scaleFactor * (z.scaled (z.sampleValue F s x qs (z.draw x t)) * _) = _
    have h : |z.sampleValue F s x qs (z.draw x t)| ≤ z.scaleFactor :=
      (F.bounded hk hv z.hp z.prob _ _ (z.budget s x qs).2.1 _ _).trans z.scale
    rw [scaled, if_pos h, ← mul_assoc, mul_div_cancel₀ _ z.positive.ne']
  · ring

theorem close (hk : 16 ≤ k) (hv : 0 < v) (x : b.X) (qs : b.Batch) :
    |(z.present F s hs).estimate (C*v^3) x qs - b.ideal s x qs| ≤ (58/100:ℝ)^k/8 := by
  unfold Presentation.estimate
  rw [← mean_equiv (enum z.Seed)]
  simp_rw [z.output F s hs (by omega : 0 < k) hv]
  by_cases hr : Load.regular b.vertex qs = true
  · simp only [if_pos hr]
    rw [← z.correct s hs x qs hr]
    simp only [mean, ← sum_mul, ← mul_assoc, ← sub_mul, abs_mul, z.unit, mul_one]
    let L := (Encoding.support (z.dict x)).toList
    have hx : L.toFinset = Encoding.support (z.dict x) := by simp [L]
    have h := Mask.uniform_seed (0 : Fin (z.digits+1)) (show L.Nodup from nodup_toList _)
      (z.sampleValue F s x qs)
    rw [hx] at h
    unfold draw
    rw [h]
    apply F.accurate hk hv z.hp z.prob _ _ (z.budget s x qs) L (nodup_toList _)
    · intro a ha
      rwa [hx, Encoding.mem_support]
    · simpa only [L, length_toList] using z.room x
  · have hf := Bool.eq_false_iff.mpr hr
    simp [hf, mean, Experiment.ideal, Experiment.eligible]
    positivity

include z in
theorem represented (hk : 16 ≤ k) (hv : 0 < v) : b.Represented D 16384 C v := by
  obtain ⟨G⟩ := exists_filter (by omega : 0 < k) hv
  intro I hI
  exact ⟨z.present G I hI, z.close G I hI hk hv⟩

end Broadcast
end RangeParity
