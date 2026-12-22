import RangeParity.Mask
import RangeParity.Replay

/-!
# Applying the finite mask law to adaptive replay

Each slot returns an optional address. The absent address (a halted run)
is kept as its own outcome when computing frequencies, but it is never
sampled or counted as a change. The sample lives only on a finite set
covering the differences between the original and fallback memories.
-/

noncomputable section
namespace RangeParity.Overlay

open RangeParity.Replay

variable {A W B Q : Type} [DecidableEq A] [DecidableEq W]

/-- The finite mask as the Boolean mask used by the operational semantics. -/
def bits (S : Finset (Option A)) : Replay.Mask A :=
  fun a => decide (some a ∈ S)

/-- Distinct original changes read in a prefix, represented by real addresses. -/
def seen (C : Finset A) (f : Memory A W) (hist : Trace A W) : Finset (Option A) :=
  (C.filter (fun a => changedSeen f hist a = true)).image some

theorem seen_subset (C : Finset A) (f : Memory A W) (hist : Trace A W) :
    seen C f hist ⊆ C.image some :=
  Finset.image_subset_image (Finset.filter_subset _ C)

/-- Identity of the discrete forced mask and the replay's local restoration. -/
theorem restore (C : Finset A) (m f : Memory A W)
    (hC : ∀ a, m a ≠ f a → a ∈ C)
    (n : ℕ) (t : Tree A W B) (j : ℕ) (S : Finset (Option A)) :
    bits (S ∪ seen C f ((run n t m).trace.take j)) =
      force f (bits S) ((run n t m).trace.take j) := by
  funext a
  have hseen : changedSeen f ((run n t m).trace.take j) a = true → a ∈ C := by
    intro h
    unfold changedSeen at h
    cases he : original ((run n t m).trace.take j) a with
    | none => simp [he] at h
    | some v =>
      have hm := original_true n t m j a v he
      apply hC
      simpa [he, hm] using h
  simp [bits, seen, force, and_iff_right_of_imp hseen]

/-- A query family with its capped execution and input distribution. -/
structure Experiment (A W B Q : Type) where
  queries : Finset Q
  weight : Q → ℝ
  depth : ℕ
  tree : Q → Tree A W B
  memory : Memory A W
  fallback : Memory A W
  changes : Finset A
  published : ℕ → A → Bool

namespace Experiment

variable (E : Experiment A W B Q)

def support : Finset (Option A) := E.changes.image some

def actual (q : Q) := run E.depth (E.tree q) E.memory

def hist (j : ℕ) (q : Q) := (E.actual q).trace.take j

def prefixSet (j : ℕ) (q : Q) := seen E.changes E.fallback (E.hist j q)

/-- The only events of interest occur while the true prefix is within budget.
For the remaining prefixes we can substitute the empty forcing set. -/
def capped (c j : ℕ) (q : Q) : Finset (Option A) :=
  if (E.prefixSet j q).card ≤ c then E.prefixSet j q else ∅

theorem capped_subset (c j : ℕ) (q : Q) :
    E.capped c j q ⊆ E.support.toList.toFinset := by
  rw [Finset.toList_toFinset]
  unfold capped
  split
  · exact seen_subset _ _ _
  · exact Finset.empty_subset _

theorem capped_card (c j : ℕ) (q : Q) : (E.capped c j q).card ≤ c := by
  unfold capped
  split
  · assumption
  · simp

def sample (S : Finset (Option A)) :=
  overlay E.memory E.fallback (bits S)

def addr (m : Memory A W) (j : ℕ) (q : Q) :=
  (run E.depth (E.tree q) m).request j

def sim (j : ℕ) (S : Finset (Option A)) := E.addr (E.sample S) j

def eligible (τ : ℝ) (m : Memory A W) (j : ℕ) (a : A) : Bool :=
  decide (τ ≤ RangeParity.Mask.freq E.queries E.weight (E.addr m j) (some a))

def simulated (τ : ℝ) (q : Q) (S : Finset (Option A)) :=
  replay (localPolicy (E.sample S) E.published (E.eligible τ))
    E.depth (E.tree q) E.memory E.fallback

theorem capped_restore (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c j : ℕ} {q : Q} (h : (E.prefixSet j q).card ≤ c) (S : Finset (Option A)) :
    E.sample (S ∪ E.capped c j q) =
      overlay E.memory E.fallback (force E.fallback (bits S) (E.hist j q)) := by
  unfold capped sample
  rw [if_pos h, show bits (S ∪ E.prefixSet j q) = _ from
    restore E.changes E.memory E.fallback hC E.depth (E.tree q) j S]
  rfl

open scoped Classical

/-- An actual discrepancy, excluding executions that exceed the budget on
a prefix on which the two traces still agree. No cap is assumed after a
disagreement. -/
def discrepancy (c : ℕ) (τ : ℝ) (q : Q) (S : Finset (Option A)) : Bool :=
  decide (E.actual q ≠ E.simulated τ q S ∧
    ∀ j < E.depth, (E.simulated τ q S).trace.take j = E.hist j q →
      (E.prefixSet j q).card ≤ c)

/-- The bad test event evaluates eligibility on the actual locally patched
sample, restricted to an agreeing prefix with at most c changes. -/
def unlikelyTest (c : ℕ) (τ L : ℝ) (q : Q) (S : Finset (Option A)) : Bool :=
  decide (∃ j < E.depth, ∃ a,
    (E.simulated τ q S).trace.take j = E.hist j q ∧
    (E.prefixSet j q).card ≤ c ∧ E.addr E.memory j q = some a ∧
    RangeParity.Mask.freq E.queries E.weight (E.addr E.memory j) (some a) < L ∧
    E.published j a = false ∧
    E.eligible τ (patch (E.sample S) ((E.simulated τ q S).trace.take j)) j a = true)

/-- A direct low-frequency change after restoring the seen words. -/
def missAt (c : ℕ) (τ : ℝ) (j : ℕ) (q : Q) (S : Finset (Option A)) : Bool :=
  let v := E.sim j (S ∪ E.capped c j q)
  decide (v q ∈ E.support ∧ RangeParity.Mask.freq E.queries E.weight v (v q) < τ)

def testAt (c : ℕ) (τ L : ℝ) (j : ℕ) (q : Q) (S : Finset (Option A)) : Bool :=
  let a := E.addr E.memory j q
  decide (RangeParity.Mask.freq E.queries E.weight (E.addr E.memory j) a < L ∧
    τ ≤ RangeParity.Mask.freq E.queries E.weight (E.sim j (S ∪ E.capped c j q)) a)

/-- The operational first-omission witness implies the event needed by the
finite mask argument. -/
theorem cover_miss (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c : ℕ} {τ : ℝ} {q : Q} {S : Finset (Option A)}
    (h : E.discrepancy c τ q S = true) :
    ∃ j ∈ Finset.range E.depth, E.missAt c τ j q S = true := by
  unfold discrepancy at h
  obtain ⟨hne,hbudget⟩ := of_decide_eq_true h
  obtain ⟨j, a, hj, hw⟩ := Replay.first_omission E.depth (E.tree q)
    E.memory E.fallback (bits S) E.published (E.eligible τ) hne
  dsimp only at hw
  obtain ⟨hprefix, _, _, hreq, _, hdiff, _, hel⟩ := hw
  have hcap := hbudget j hj hprefix
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  let restored := overlay E.memory E.fallback (force E.fallback (bits S) (E.hist j q))
  have hv : E.sim j (S ∪ E.capped c j q) = E.addr restored j := by
    unfold sim
    rw [E.capped_restore hC hcap]
  have ha : E.addr restored j q = some a := hreq
  have hlow : RangeParity.Mask.freq E.queries E.weight (E.addr restored j) (some a) < τ :=
    lt_of_not_ge (of_decide_eq_false hel)
  unfold missAt
  dsimp only
  rw [hv, ha]
  exact decide_eq_true ⟨Finset.mem_image_of_mem some (hC a hdiff), hlow⟩

theorem cover_test (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c : ℕ} {τ L : ℝ} {q : Q} {S : Finset (Option A)}
    (h : E.unlikelyTest c τ L q S = true) :
    ∃ j ∈ Finset.range E.depth, E.testAt c τ L j q S = true := by
  unfold unlikelyTest at h
  obtain ⟨j,hj,a,hprefix,hcap,ha,hlow,_,hel⟩ := of_decide_eq_true h
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  have heq : patch (E.sample S) (E.hist j q) = E.sample (S ∪ E.capped c j q) := by
    rw [E.capped_restore hC hcap]
    exact patch_eq_overlay E.depth (E.tree q) E.memory E.fallback (bits S) j
  rw [hprefix, heq] at hel
  unfold testAt
  dsimp only
  rw [ha]
  exact decide_eq_true ⟨hlow, of_decide_eq_true hel⟩

/-- The probability of the actual discrepancy before the prefix cap,
at an arbitrary eligibility threshold. -/
theorem discrepancy_bound {p τ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hτ : 0 ≤ τ)
    (hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q)
    (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes) (c : ℕ) :
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight (E.discrepancy c τ) ≤
      (E.depth : ℝ) * ((E.changes.card : ℝ) * τ / p^c) := by
  have hcard : E.support.card = E.changes.card :=
    Finset.card_image_of_injective _ (Option.some_injective A)
  rw [← hcard, ← Finset.card_range E.depth]
  refine RangeParity.Mask.slot_union hp.le hp' hμ (Finset.range E.depth) _
    (E.missAt c τ) (fun _ _ _ h => E.cover_miss hC h) ?_
  intro j _
  apply (le_div_iff₀ (pow_pos hp c)).mpr
  rw [mul_comm]
  exact RangeParity.Mask.first_omission hp.le hp' E.support.nodup_toList hμ
    (E.capped c j) (fun q _ => E.capped_subset c j q) (fun q _ => E.capped_card c j q)
    E.support hτ (E.sim j) (E.missAt c τ j) (fun _ _ _ h => of_decide_eq_true h)

/-- Both numerical bounds in one invocation, using the same Bernoulli
mask for the entire capped adaptive computation, including writes. -/
theorem replay_bounds {p s U : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q)
    (hμsum : (∑ q ∈ E.queries, E.weight q) ≤ 1)
    (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    (hs : 0 < s) (hU : 0 < U)
    (hsize : (E.changes.card : ℝ) ≤ s * U^4) (htime : (E.depth : ℝ) ≤ U^2)
    (c : ℕ) :
    let τ := p^c / (s * U^16)
    let L := τ * p^c / U^16
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight
      (E.discrepancy c τ) ≤ 1 / U^10 ∧
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight
      (E.unlikelyTest c τ L) ≤ 1 / U^14 := by
  intro τ L
  have hcard : E.support.card = E.changes.card :=
    Finset.card_image_of_injective _ (Option.some_injective A)
  refine RangeParity.Mask.overlay_errors hp hp' E.support.nodup_toList hμ hμsum
    (Finset.range E.depth) E.support (E.capped c) (c := c)
    (fun j _ q _ => E.capped_subset c j q) (fun j _ q _ => E.capped_card c j q)
    hs hU (by rwa [hcard]) (by rwa [Finset.card_range])
    (E.addr E.memory) E.sim (E.missAt c τ) (E.testAt c τ L)
    (E.discrepancy c τ) (E.unlikelyTest c τ L)
    (fun _ _ _ h => E.cover_miss hC h) (fun _ _ _ h => E.cover_test hC h) ?_ ?_
  · intro j _ q _ S h
    exact of_decide_eq_true h
  · intro j _ q _ S h
    exact of_decide_eq_true h

end Experiment
end RangeParity.Overlay
