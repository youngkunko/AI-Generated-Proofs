import RangeParity.BadCharge
import RangeParity.CycleProtocol

/-!
# Finite lower bound for an indexed family of butterfly windows

An input consists of the true focal trials, work estimates and one
description of those same trials from each epoch. No construction below
takes a simulation or an approximation hypothesis. The statement does not
quantify over arbitrary dynamic data structures or generate an update
schedule from a problem size.
-/
noncomputable section
namespace RangeParity
open Finset

abbrev K : ℕ := 4 * 16384 * (4096+1)

variable {Ω : Type} [Fintype Ω] {E : Finset ℕ}

/-- The true inputs and their accounting, before either mask is sampled. -/
structure TrialsModel (Ω : Type) [Fintype Ω] (E : Finset ℕ) where
  W : ℕ
  wide : 2 ≤ W
  epochs : ∀ i ∈ E, 1 ≤ i ∧ i ≤ W
  depths : ∀ i ∈ E, E.card ≤ i+1
  μ : Law Ω
  uniform : ∀ ω, μ.w ω = (Fintype.card Ω : ℝ)⁻¹
  Q : Ω → ℕ
  correct : Ω → Bool
  accurate : (133:ℝ)/200 ≤ μ.avg (fun x => if correct x then 1 else 0)
  a : ℝ
  ρ : ℝ
  work : BadCharge.Work μ E W a ρ
  owner : Ω → ℕ → Option ℕ
  frequency : Ω → ℕ → ℝ

namespace TrialsModel
variable (m : TrialsModel Ω E)

def trace (h : ℕ) (ω : Ω) : Traffic.Trace ℕ E h :=
  Traffic.ofFrequencies h m.wide m.epochs (range (m.Q ω)) (m.owner ω) (m.frequency ω)

theorem length (h : ℕ) (ω : Ω) : (m.trace h ω).slots.card ≤ m.Q ω := (card_range _).le

def run := m.work.toRun m.Q m.correct m.accurate m.trace m.length

def bound : ℝ := m.μ.avg (fun x => (m.Q x : ℝ)) + 3 * (m.a + m.ρ * (m.a+1)) / m.W

theorem cost : m.run.cost ≤ m.bound :=
  m.work.toRun_cost m.Q m.correct m.accurate m.trace m.length

theorem short {ω : Ω} {v : ℕ} (hv : 0 < v) (small : K*v^3 ≤ E.card)
    (ht : m.run.probes ω ≤ E.card * (v^2+1)) :
    m.work.valid ω = true ∧ m.Q ω ≤ m.W^2 :=
  BadCharge.valid_and_short (by decide : 2 ≤ K) hv small
    (by exact_mod_cast m.work.epochs) ht

/-- Each window gives a uniform reindexing of the same trial space. On
valid inputs, names of the last writers and frequencies of actual reads
must agree across all descriptions. These conditions concern true queries
only, with neither mask nor any counterfactual probe in the agreement. -/
structure Window (i : ℕ) where
  u : Cycle i
  width : u.W = m.W
  patch : u.Patch
  point : u.History × u.Q ≃ Ω
  valid : ∀ x q, m.work.valid (point (x,q)) = true → u.valid x = true
  answer : ∀ x q, m.work.valid (point (x,q)) = true → m.correct (point (x,q)) = true →
    m.Q (point (x,q)) ≤ m.W^2 →
    (Replay.run (u.W^2) (u.tree x q) (u.memory x)).answer = some (u.target x q)
  length : ∀ x q, m.work.valid (point (x,q)) = true →
    (Replay.run (u.W^2) (u.tree x q) (u.memory x)).trace.length ≤ m.Q (point (x,q))
  lastWrite : ∀ x q, m.work.valid (point (x,q)) = true → ∀ j a w,
    (Replay.run (u.W^2) (u.tree x q) (u.memory x)).trace[j]? = some (.read a w) →
    w ≠ u.fallback x a → m.owner (point (x,q)) j = some i
  frequency : ∀ x q, m.work.valid (point (x,q)) = true → ∀ j a,
    (Replay.run (u.W^2) (u.tree x q) (u.memory x)).request j = some a →
    m.frequency (point (x,q)) j = ((u.replay 0).source x).frequency j a

namespace Window
variable {m} {i : ℕ} (w : m.Window i)

def trials (hi : i ∈ E) {v : ℕ} (hv : 0 < v) (small : K*v^3 ≤ E.card) :
    (w.u.replay v).TrialMap m.run i where
  epoch := hi
  point := w.point
  uniform := m.uniform
  valid := fun x q _ ht => w.valid x q (m.short hv small ht).1
  answer := fun x q hc ht => w.answer x q (m.short hv small ht).1 hc (m.short hv small ht).2
  changes := by
    intro x q _ ht j hj
    have ok := (m.short hv small ht).1
    simp only [Overlay.changedSlots, mem_filter] at hj
    obtain ⟨hj, a, word, hr, hf⟩ := hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le (w.length x q ok)),
      w.lastWrite x q ok j a word hr hf⟩
  tests := by
    intro x q _ ht j hj
    have ok := (m.short hv small ht).1
    simp only [Overlay.Experiment.potential, mem_filter] at hj
    obtain ⟨_, a, ha, hl, hu⟩ := hj
    change (Replay.run (w.u.W^2) (w.u.tree x q) (w.u.memory x)).request j = some a at ha
    have hj : j < (Replay.run (w.u.W^2) (w.u.tree x q) (w.u.memory x)).trace.length := by
      by_contra! hn
      simp [Replay.Outcome.request, List.getElem?_eq_none hn] at ha
    refine mem_filter.mpr ⟨mem_range.mpr (hj.trans_le (w.length x q ok)), ?_⟩
    change Traffic.low m.W i (v^2) ≤ m.frequency (w.point (x,q)) j ∧
      m.frequency (w.point (x,q)) j < Traffic.high m.W i
    rw [← w.width, ← w.u.low_eq v, ← w.u.high_eq v, w.frequency x q ok j a ha]
    exact ⟨hl, hu⟩

def epoch (hi : i ∈ E) {v : ℕ} (hv : 0 < v) (small : K*v^3 ≤ E.card) :
    m.run.Epoch i v 4096 where
  k := w.u.k
  hk := w.u.bigBatch
  replay := w.u.replay v
  index := w.trials hi hv small
  protocol := w.patch.broadcast v (m.depths i hi) (by
    have hD : E.card ≤ m.W := by exact_mod_cast m.work.epochs
    rw [w.width]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < K)).trans (small.trans hD))

end Window

/-- A single window per epoch works at all test budgets. -/
theorem certificates (views : ∀ i ∈ E, Nonempty (m.Window i)) :
    m.run.HasCertificates 16384 4096 := by
  apply m.run.certificates_of_epochs
  intro v hv small i hi
  obtain ⟨w⟩ := views i hi
  exact ⟨w.epoch hi hv small⟩

/-- The finite result, with the expected cost of discarded histories charged. -/
theorem five_thirds (large : K ≤ E.card) (views : ∀ i ∈ E, Nonempty (m.Window i)) :
    (E.card:ℝ) ^ (5/3:ℝ) ≤ 200 * (K:ℝ) *
      (m.μ.avg (fun x => (m.Q x : ℝ)) + 3 * (m.a + m.ρ * (m.a+1)) / m.W) := by
  exact (m.run.five_thirds_of_certificates (by decide) large (m.certificates views)).trans
    (mul_le_mul_of_nonneg_left m.cost (by positivity))

end TrialsModel
end RangeParity
