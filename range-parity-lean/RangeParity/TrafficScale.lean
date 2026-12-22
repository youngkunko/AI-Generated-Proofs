import RangeParity.Traffic
import RangeParity.FirstReplay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the actual frequency band

The integer bucket uses the true slot frequency on the common memory, before
either sample. Only the center depends on the epoch and the budget. We give
both an abstract slot constructor and its specialization to an actual replay
tree with the last-write owner of each address.
-/
noncomputable section
namespace RangeParity.Traffic
open Finset
open scoped Classical

/-- The real epoch size and the thresholds used for a slot at that epoch. -/
def epochSize (W i : ℕ) : ℝ := (i:ℝ) * (W:ℝ)^(128*(i+1))
def low (W i h : ℕ) : ℝ :=
  (((W:ℝ)^16)⁻¹)^(2*h) / (epochSize W i * (W:ℝ)^33)
def high (W i : ℕ) : ℝ := (W:ℝ)^8 / epochSize W i

/-- Agreement with the two stages in the first replay coupling. -/
theorem low_eq (W i h : ℕ) :
    let p := ((W:ℝ)^16)⁻¹
    let s := epochSize W i * W
    low W i h = (p^h / (s * (W:ℝ)^16)) * p^h / (W:ℝ)^16 := by
  intro p s
  change p^(2*h) / (epochSize W i * (W:ℝ)^33) = _
  rw [two_mul, pow_add, show (W:ℝ)^33 = (W:ℝ) * (W:ℝ)^16 * (W:ℝ)^16 by ring]
  simp only [s, div_eq_mul_inv, mul_inv_rev]
  ring

/-- For 0 < f ≤ 1 this is the integer part of log base W of 1/f. Null
slots have a default bucket. They never need to be counted as tests. -/
def bucketOf (W : ℕ) (f : ℝ) : ℤ :=
  if h : ∃ e : ℕ, 1 < f * (W:ℝ)^(e+1) then (Nat.find h : ℤ) else 0

def center (h i : ℕ) : ℤ := 128 * ((i:ℤ)+1) + 34 + 32 * h

theorem center_spaced (E : Finset ℕ) (h : ℕ) : Spaced E (center h) := by
  intro i _ j _ _
  unfold center
  omega

private theorem low_inv (W i h : ℕ) :
    low W i h = ((i:ℝ) * (W:ℝ)^(128*(i+1)+33+32*h))⁻¹ := by
  rw [low, epochSize, show 32*h = 16*(2*h) by omega, pow_add, pow_add,
    pow_mul (W:ℝ) 16 (2*h), inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- A precise integer bound for the whole closed-open band, including its
lower endpoint. The one-unit slack absorbs the depth factor i. -/
theorem bucket_band {W i h : ℕ} {f : ℝ} (hW : 2 ≤ W) (hi : 1 ≤ i)
    (hiW : i ≤ W) (hl : low W i h ≤ f) (hu : f < high W i) :
    128 * ((i:ℤ)+1) - 8 ≤ bucketOf W f ∧ bucketOf W f ≤ center h i := by
  have hw : (1:ℝ) < W := by exact_mod_cast (show 1 < W by omega)
  have hw0 : (0:ℝ) < W := zero_lt_one.trans hw
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0:ℝ) < i := zero_lt_one.trans_le hi'
  let x := 128*(i+1)
  let u := x+33+32*h
  rw [low_inv] at hl
  change ((i:ℝ) * (W:ℝ)^u)⁻¹ ≤ f at hl
  have hf : 0 ≤ f := (by positivity : 0 ≤ ((i:ℝ) * (W:ℝ)^u)⁻¹).trans hl
  have hunit : 1 ≤ f * (W:ℝ)^(u+1) := by
    calc
      1 = ((i:ℝ) * (W:ℝ)^u)⁻¹ * ((i:ℝ) * (W:ℝ)^u) :=
        (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ f * ((i:ℝ) * (W:ℝ)^u) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ f * (W:ℝ)^(u+1) := by
        rw [pow_succ, mul_comm ((W:ℝ)^u)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hiW) (by positivity)) hf
  have htop : 1 < f * (W:ℝ)^(u+1+1) := by
    rw [pow_succ _ (u+1), ← mul_assoc]
    exact hw.trans_le (le_mul_of_one_le_left hw0.le hunit)
  have hex : ∃ e : ℕ, 1 < f * (W:ℝ)^(e+1) := ⟨u+1,htop⟩
  rw [bucketOf, dif_pos hex]
  have hmax := Nat.find_min' hex htop
  have hmin : x < Nat.find hex + 1 + 8 := by
    by_contra! hbad
    have hhit := Nat.find_spec hex
    rw [high, epochSize] at hu
    change f < (W:ℝ)^8 / ((i:ℝ) * (W:ℝ)^x) at hu
    have hcap : f * (W:ℝ)^x < (W:ℝ)^8 := by
      apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity)).mp hu)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hi') hf
    apply (not_lt_of_ge hcap.le)
    calc
      _ < (f * (W:ℝ)^(Nat.find hex+1)) * (W:ℝ)^8 :=
        lt_mul_of_one_lt_left (by positivity) hhit
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.le hbad) hf
  unfold center
  dsimp [u,x] at hmin hmax
  omega

theorem bucket_window {W i h : ℕ} {f : ℝ} (hW : 2 ≤ W) (hi : 1 ≤ i)
    (hiW : i ≤ W) (hl : low W i h ≤ f) (hu : f < high W i) :
    InWindow h (center h i) (bucketOf W f) := by
  obtain ⟨hlo,hup⟩ := bucket_band hW hi hiW hl hu
  exact ⟨le_trans (by unfold center; omega) hlo,hup⟩

/-- Construct charge sets uniformly at all epochs from the true slots, their
common frequencies and last-write owners. The owner may be absent. -/
def ofFrequencies {σ : Type*} {E : Finset ℕ} {W : ℕ} (h : ℕ)
    (hW : 2 ≤ W) (epochs : ∀ i ∈ E, 1 ≤ i ∧ i ≤ W)
    (slots : Finset σ) (owner : σ → Option ℕ) (f : σ → ℝ) : Trace σ E h where
  slots := slots
  changes i := slots.filter fun j => owner j = some i
  tests i := slots.filter fun j => low W i h ≤ f j ∧ f j < high W i
  changes_sub _ _ := filter_subset _ _
  tests_sub _ _ := filter_subset _ _
  disjoint := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro s hsi hsj
    exact hij (Option.some.inj ((mem_filter.mp hsi).2.symm.trans (mem_filter.mp hsj).2))
  scale := center h
  spaced := center_spaced _ _
  bucket j := bucketOf W (f j)
  window := by
    intro i hi j hj
    obtain ⟨_,lo,up⟩ := mem_filter.mp hj
    exact bucket_window hW (epochs i hi).1 (epochs i hi).2 lo up


section Actual
variable {A V B Q : Type} {E : Finset ℕ} {W : ℕ}
variable (h : ℕ) (hW : 2 ≤ W) (epochs : ∀ i ∈ E, 1 ≤ i ∧ i ≤ W)
  (z : Overlay.Experiment A V B Q) (q : Q) (owner : A → Option ℕ)

/-- Look up the true address and its probability on the actual memory.
This quantity ignores publications, changes and fallback. -/
def actualFrequency (z : Overlay.Experiment A V B Q) (q : Q) (j : ℕ) :=
  match (z.actual q).request j with
  | none => 0
  | some a => z.frequency j a

/-- A concrete charge trace using the same true query tree for all epochs. -/
def ofReplay : Trace ℕ E h :=
  ofFrequencies h hW epochs (range (z.actual q).trace.length)
    (fun j => ((z.actual q).request j).bind owner) (actualFrequency z q)

theorem ofReplay_length :
    (ofReplay h hW epochs z q owner).slots.card = (z.actual q).trace.length :=
  card_range _

theorem ofReplay_tests (i : ℕ) :
    (ofReplay h hW epochs z q owner).tests i =
      z.potential (low W i h) (high W i) q := by
  ext j
  simp only [ofReplay, ofFrequencies, Overlay.Experiment.potential,
    mem_filter, mem_range]
  constructor
  · rintro ⟨hj,hl,hu⟩
    have hd := Replay.run_length_le z.depth (z.tree q) z.memory
    refine ⟨hj.trans_le hd, ((z.actual q).trace[j]).address, ?_⟩
    have ha : (z.actual q).request j = some ((z.actual q).trace[j]).address := by
      simp [Replay.Outcome.request, List.getElem?_eq_getElem hj]
    simp only [actualFrequency, ha] at hl hu
    exact ⟨ha,hl,hu⟩
  · rintro ⟨_,a,ha,hl,hu⟩
    change (z.actual q).request j = some a at ha
    have hj : j < (z.actual q).trace.length := by
      by_contra! hn
      simp [Replay.Outcome.request, List.getElem?_eq_none hn] at ha
    exact ⟨hj,by simpa only [actualFrequency,ha] using hl,
      by simpa only [actualFrequency,ha] using hu⟩

/-- In a tree compressed to original reads, every recorded reply comes from
the initial memory. Ownership of the genuine differences then suffices for
the change obligation with any epoch-specific fallback. -/
theorem ofReplay_changes {i : ℕ} (fallback : A → V)
    (original : ∀ (j : ℕ) (a : A) (v : V), (z.actual q).trace[j]? = some (Replay.Event.read a v) → v = z.memory a)
    (owns : ∀ a, z.memory a ≠ fallback a → owner a = some i) :
    Overlay.changedSlots fallback (z.actual q).trace ⊆
      (ofReplay h hW epochs z q owner).changes i := by
  intro j hj
  obtain ⟨hj,a,v,hr,hf⟩ := mem_filter.mp hj
  rw [original j a v hr] at hf
  refine mem_filter.mpr ⟨hj,?_⟩
  simp only [Replay.Outcome.request,hr,Option.map_some,Replay.Event.address,
    Option.bind_some,owns a hf]

/-- Read-only paths satisfy the original-reply premise without requiring a
syntactic characterization of all continuations, including unreachable ones. -/
theorem read_only_original (n : ℕ) (t : Replay.Tree A V B) (m : A → V)
    (hro : ∀ a v, Replay.Event.write a v ∉ (Replay.run n t m).trace)
    (j : ℕ) (a : A) (v : V)
    (hr : (Replay.run n t m).trace[j]? = some (Replay.Event.read a v)) :
    v = m a := by
  induction n generalizing t j with
  | zero => cases t <;> simp [Replay.run] at hr
  | succ n ih =>
    cases t with
    | halt => simp [Replay.run] at hr
    | write b w _ => exact (hro b w (by simp [Replay.run, Replay.Outcome.push])).elim
    | read b next =>
      cases j with
      | zero =>
        simp [Replay.run, Replay.Outcome.push] at hr
        exact hr.2.symm.trans (congrArg m hr.1)
      | succ j =>
        apply ih (next (m b)) _ j hr
        intro x y hy
        exact hro x y (List.mem_cons_of_mem _ hy)

end Actual
end RangeParity.Traffic
