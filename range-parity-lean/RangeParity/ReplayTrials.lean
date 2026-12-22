import RangeParity.ReplayCoupling
import RangeParity.Run

/-!
# From retained trials to an operational first-mask certificate

The interface asks only for a uniform indexing of the input distribution
and per-trace facts about the true run. Membership in the actual charge
sets suffices. The proof uses no assumption about the aggregate retained
mass or the success probability of a simulation.
-/

noncomputable section
namespace RangeParity.FirstMask.ReplayData
open Finset Moment Batching
open scoped Classical

variable {k c : ℕ} {Ω : Type} [Fintype Ω] {E : Finset ℕ}

/-- A slot in a history is identified by its index on the compressed
trace. A correct short trial must be represented by the specified tree.
The charged sets may include additional slots. -/
structure TrialMap (a : ReplayData k c) (z : Run Ω ℕ E) (i : ℕ) where
  epoch : i ∈ E
  point : a.History × a.Query ≃ Ω
  uniform : ∀ ω, z.μ.w ω = (Fintype.card Ω : ℝ)⁻¹
  valid : ∀ x q, z.correct (point (x,q)) = true → z.probes (point (x,q)) ≤ E.card * (c+1) → a.valid x = true
  answer : ∀ x q, z.correct (point (x,q)) = true →
    z.probes (point (x,q)) ≤ E.card * (c+1) →
    ((a.source x).actual q).answer = some (a.target x q)
  changes : ∀ x q, z.correct (point (x,q)) = true →
    z.probes (point (x,q)) ≤ E.card * (c+1) →
    Overlay.changedSlots (a.fallback x) ((a.source x).actual q).trace ⊆
      (z.trace c (point (x,q))).changes i
  tests : ∀ x q, z.correct (point (x,q)) = true →
    z.probes (point (x,q)) ≤ E.card * (c+1) →
    (a.source x).potential a.L a.H q ⊆ (z.trace c (point (x,q))).tests i

namespace TrialMap
variable {a : ReplayData k c} {z : Run Ω ℕ E} {i : ℕ} (m : TrialMap a z i)

/-- This event uses only the true trial, before either mask is drawn. -/
def kept (x : a.History) (q : a.Query) : Prop :=
  z.correct (m.point (x,q)) = true ∧
  z.probes (m.point (x,q)) ≤ E.card * (c+1) ∧
  i ∉ (z.trace c (m.point (x,q))).bad (c^2)

/-- Both local budgets follow from the epoch charge sets and the definition
of a bad epoch. In particular they are not assumed in the indexing data. -/
theorem local_retention {x : a.History} {q : a.Query} (hk : m.kept x q) :
    a.valid x = true ∧
    (a.source x).retained a.L a.H c q (a.target x q) = true := by
  obtain ⟨hc, ht, hi⟩ := hk
  have hchanges : ((z.trace c (m.point (x,q))).changes i).card ≤ c := by
    apply Nat.le_of_not_gt
    intro h
    exact hi (mem_filter.mpr ⟨m.epoch, Or.inl h⟩)
  have htests : ((z.trace c (m.point (x,q))).tests i).card ≤ c^2 := by
    apply Nat.le_of_not_gt
    intro h
    exact hi (mem_filter.mpr ⟨m.epoch, Or.inr h⟩)
  refine ⟨m.valid x q hc ht, ?_⟩
  simp only [Overlay.Experiment.retained, decide_eq_true_eq]
  exact ⟨m.answer x q hc ht,
    (card_le_card (m.changes x q hc ht)).trans hchanges,
    (card_le_card (m.tests x q hc ht)).trans htests⟩

/-- Reindex the run's expectation as two nested uniform expectations. -/
theorem mass_index :
    (z.trials c).mass i =
      mean (fun x => mean fun q => (z.trials c).keep i (m.point (x,q))) := by
  rw [← joint_mean (fun u => (z.trials c).keep i (m.point u)),
    mean_equiv m.point ((z.trials c).keep i)]
  change (∑ ω, z.μ.w ω * (z.trials c).keep i ω) = _
  simp only [mean, m.uniform, mul_sum]

theorem keep_eq (x : a.History) (q : a.Query) :
    (z.trials c).keep i (m.point (x,q)) = if m.kept x q then 1 else 0 := by
  unfold Trials.keep
  apply if_congr _ rfl rfl
  rfl

/-- When the program's own short flag includes every correct short trial,
its mass bounds the mass on the run, even for nonminimal charge sets. -/
theorem mass_le (hshort : ∀ x q, z.correct (m.point (x,q)) = true →
    z.probes (m.point (x,q)) ≤ E.card * (c+1) → a.short x q = true) :
    (z.trials c).mass i ≤ a.mass := by
  rw [m.mass_index]
  apply mean_mono
  intro x
  apply mean_mono
  intro q
  rw [m.keep_eq]
  by_cases hk : m.kept x q
  · obtain ⟨hv, hr⟩ := m.local_retention hk
    simp [good, hk, hv, hr, hshort x q hk.1 hk.2.1]
  · rw [if_neg hk]
    split <;> simp

/-- Restrict only the analytical retention flag. The experiment, its
row enumeration and every decoded answer are definitionally unchanged. -/
def restrict : ReplayData k c :=
  { a with short := fun x q => decide (m.kept x q) }

theorem restrict_good (x : a.History) (q : a.Query) :
    m.restrict.good x q = true ↔ m.kept x q := by
  change (a.valid x && decide (m.kept x q) &&
    (a.source x).retained a.L a.H c q (a.target x q)) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.1.2, fun h =>
    ⟨⟨(m.local_retention h).1, h⟩, (m.local_retention h).2⟩⟩

theorem retained_mass : (z.trials c).mass i = m.restrict.mass := by
  rw [m.mass_index]
  unfold mass density
  congr 1
  funext x
  congr 1
  funext q
  rw [m.keep_eq]
  exact if_congr (m.restrict_good x q).symm rfl rfl

/-- Exact first-mask certificate for the requested retained mass, with
the original, unmodified experiment. No simulation estimate is supplied. -/
def toCoupling : Coupling a.experiment ((z.trials c).mass i) c := by
  rw [m.retained_mass]
  exact m.restrict.toCoupling

include m in
theorem preserve : (z.trials c).mass i ≤ a.experiment.rate + 1/200 :=
  m.toCoupling.preserve

end TrialMap
end RangeParity.FirstMask.ReplayData
