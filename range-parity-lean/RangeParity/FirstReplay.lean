import RangeParity.Overlay

/-!
# The first replay with local caps

The certificates use two different counts. A true path is charged for every
slot in its frequency band. A replay counts only the tests it performs, using
the current patched sample. No set of candidate tests is given to the decoder.
This file proves the two pathwise obligations of the first-mask coupling.
-/

noncomputable section
namespace RangeParity.Overlay

open RangeParity.Replay
open scoped Classical

variable {A W B Q : Type} [DecidableEq A] [DecidableEq W]

/-- Count changed replies at read slots, using only the transcript and fallback.
On a compressed tree each address is read at most once. The bounds below still
hold for trees that read the same address more than once. -/
def changedSlots (f : Memory A W) (t : Trace A W) : Finset ℕ :=
  (Finset.range t.length).filter fun j =>
    ∃ a w, t[j]? = some (.read a w) ∧ w ≠ f a

omit [DecidableEq W] in
private theorem original_mem (t : Trace A W) (a : A) (w : W)
    (h : original t a = some w) : Event.read a w ∈ t := by
  induction t with
  | nil => simp [original] at h
  | cons e t ih =>
    cases e with
    | read b u =>
      by_cases he : a = b
      · subst b
        have hw : u = w := by simpa [original] using h
        subst u
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by simpa [original, he] using h))
    | write b u =>
      by_cases he : a = b
      · simp [original, he] at h
      · exact List.mem_cons_of_mem _ (ih (by simpa [original, he] using h))

/-- A distinct change in any prefix has a witness among the full trace's
charged slots. A first write never creates such a witness. -/
theorem seen_take_le (C : Finset A) (f : Memory A W) (t : Trace A W) (j : ℕ) :
    (seen C f (t.take j)).card ≤ (changedSlots f t).card := by
  let addr : ℕ → Option A := fun i => (t[i]?).map Event.address
  have hsub : seen C f (t.take j) ⊆ (changedSlots f t).image addr := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have he := (Finset.mem_filter.mp ha).2
    unfold changedSeen at he
    cases ho : original (t.take j) a with
    | none => simp [ho] at he
    | some w =>
      have hdiff : w ≠ f a := by simpa [ho] using he
      have hm : Event.read a w ∈ t :=
        List.mem_of_mem_take (original_mem (t.take j) a w ho)
      obtain ⟨i, hi, hw⟩ := List.mem_iff_getElem.mp hm
      have hs : t[i]? = some (.read a w) := by rw [List.getElem?_eq_getElem hi, hw]
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, a, w, hs, hdiff⟩, ?_⟩
      simp [addr, hs, Event.address]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

namespace Experiment

variable (E : Experiment A W B Q)

/-- Slot frequency on the true memory, measured before either mask. -/
def frequency (j : ℕ) (a : A) : ℝ :=
  RangeParity.Mask.freq E.queries E.weight (E.addr E.memory j) (some a)

/-- A sender can publish precisely these slot-address pairs. -/
def publish (H : ℝ) : Experiment A W B Q :=
  { E with published := fun j a => decide (H ≤ E.frequency j a) }

def Publishes (H : ℝ) : Prop :=
  ∀ j a, H ≤ E.frequency j a → E.published j a = true

omit [DecidableEq W] in
theorem publish_spec (H : ℝ) : (E.publish H).Publishes H := by
  intro j a ha
  exact decide_eq_true (show H ≤ E.frequency j a from ha)

/-- The list cost counts different slots even when their addresses coincide. -/
def heavy [Fintype A] (H : ℝ) (j : ℕ) : Finset A :=
  Finset.univ.filter fun a => H ≤ E.frequency j a

omit [DecidableEq W] in
theorem publication_cost [Fintype A] (H : ℝ)
    (hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q)
    (hn : (∑ q ∈ E.queries, E.weight q) ≤ 1) :
    (∑ j ∈ Finset.range E.depth, ((E.heavy H j).card : ℝ)) * H ≤ E.depth := by
  have single (j : ℕ) : ((E.heavy H j).card : ℝ) * H ≤ 1 := by
    let U := E.heavy H j
    have hb := RangeParity.Mask.freq_total_le hμ hn (E.addr E.memory j) (U.image some)
    rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)] at hb
    calc
      _ = ∑ _a ∈ U, H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ U, E.frequency j a :=
        Finset.sum_le_sum (fun _ ha => (Finset.mem_filter.mp ha).2)
      _ ≤ 1 := hb
  rw [Finset.sum_mul]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] using
    Finset.sum_le_sum (s := Finset.range E.depth) (fun j _ => single j)

/-- Potential tests charged to the true trace, independently of the sample. -/
def potential (L H : ℝ) (q : Q) : Finset ℕ :=
  (Finset.range E.depth).filter fun j =>
    ∃ a, E.addr E.memory j q = some a ∧ L ≤ E.frequency j a ∧ E.frequency j a < H

/-- Reconstruct each test decision from the replay prefix. Published reads
and writes consume no tests. The only memory used for the frequency
calculation is the sample patched with earlier replies. -/
def tests (τ : ℝ) (q : Q) (S : Finset (Option A)) : Finset ℕ :=
  let t := (E.simulated τ q S).trace
  (Finset.range E.depth).filter fun j =>
    ∃ a w, t[j]? = some (.read a w) ∧ E.published j a = false ∧
      E.eligible τ (patch (E.sample S) (t.take j)) j a = true

/-- Local part of retention. Global admissibility and the original cost
cutoff can be intersected with this event by the caller. -/
def retained (L H : ℝ) (h : ℕ) (q : Q) (ans : B) : Bool :=
  decide ((E.actual q).answer = some ans ∧
    (changedSlots E.fallback (E.actual q).trace).card ≤ h ∧
    (E.potential L H q).card ≤ h^2)

/-- The decoder aborts on sample overflow or either local cap violation.
All counters increase along a path, so a final cap check suffices. -/
def cappedAnswer (τ : ℝ) (h cap : ℕ) (q : Q) (S : Finset (Option A)) : Option B :=
  let out := E.simulated τ q S
  if S.card ≤ cap ∧ (changedSlots E.fallback out.trace).card ≤ h ∧
    (E.tests τ q S).card ≤ h^2 then out.answer else none

variable {L H τ : ℝ} {h cap : ℕ} {q : Q} {S : Finset (Option A)} {ans : B}

/-- The prefix-budget field of the first-mask coupling. -/
theorem retained_budget (hr : E.retained L H h q ans = true) :
    ∀ j < E.depth, (E.prefixSet j q).card ≤ h := by
  unfold retained at hr
  have hc := (of_decide_eq_true hr).2.1
  intro j _
  exact (seen_take_le E.changes E.fallback (E.actual q).trace j).trans hc

/-- A test on an exact replay is one of the charged true slots unless
the mask creates the low-frequency event bounded by the overlay lemma. -/
theorem tests_subset (hp : E.Publishes H)
    (hb : ∀ j < E.depth, (E.prefixSet j q).card ≤ h)
    (he : E.actual q = E.simulated τ q S)
    (ht : E.unlikelyTest h τ L q S = false) :
    E.tests τ q S ⊆ E.potential L H q := by
  intro j hj
  unfold tests at hj
  obtain ⟨hj, a, w, hw, hn, hy⟩ := Finset.mem_filter.mp hj
  have hrequest : E.addr E.memory j q = some a := by
    change (E.actual q).request j = some a
    rw [he]
    simp [Outcome.request, hw, Event.address]
  refine Finset.mem_filter.mpr ⟨hj, a, hrequest, ?_, ?_⟩
  · have hlt := Finset.mem_range.mp hj
    by_contra! hlow
    have hprefix : (E.simulated τ q S).trace.take j = E.hist j q := by
      rw [← he]
      rfl
    unfold unlikelyTest at ht
    exact (of_decide_eq_false ht) ⟨j, hlt, a, hprefix, hb j hlt, hrequest, hlow, hn, hy⟩
  · exact lt_of_not_ge fun hge => Bool.false_ne_true (hn.symm.trans (hp j a hge))

/-- Exact replay, absence of an unlikely test, and an in-budget sample
suffice for an actual return with the desired answer. -/
theorem faithful (hp : E.Publishes H) (hr : E.retained L H h q ans = true)
    (he : E.actual q = E.simulated τ q S)
    (ht : E.unlikelyTest h τ L q S = false) (hc : S.card ≤ cap) :
    E.cappedAnswer τ h cap q S = some ans := by
  have hsub := E.tests_subset hp (E.retained_budget hr) he ht
  unfold retained at hr
  obtain ⟨ha, hd, hb⟩ := of_decide_eq_true hr
  have htests := (Finset.card_le_card hsub).trans hb
  rw [he] at ha hd
  unfold cappedAnswer
  exact (if_pos ⟨hc, hd, htests⟩).trans ha

/-- Remove the exact-replay premise using the discrepancy event on prefixes
whose forced sets stay in budget. -/
theorem faithful_of_no_discrepancy (hp : E.Publishes H)
    (hr : E.retained L H h q ans = true)
    (hm : E.discrepancy h τ q S = false)
    (ht : E.unlikelyTest h τ L q S = false) (hc : S.card ≤ cap) :
    E.cappedAnswer τ h cap q S = some ans := by
  refine E.faithful hp hr ?_ ht hc
  by_contra hne
  unfold discrepancy at hm
  exact (of_decide_eq_false hm) ⟨hne, fun j hj _ => E.retained_budget hr j hj⟩

end Experiment
end RangeParity.Overlay
