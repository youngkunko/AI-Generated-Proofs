import RangeParity.Presentation
import RangeParity.Load

/-!
# Comparing the two simulations at one epoch

The first experiment may abort separately on each query. The second one
sees a selector and a tuple, and its real output has a pointwise error
budget. Only the first experiment defines the successful query sets.
-/

noncomputable section
namespace RangeParity
open Finset Moment Batching

structure Experiment (k : ℕ) where
  rows : ℕ
  queries : ℕ
  depth : ℕ
  vertices : ℕ
  vertex : Fin depth → Fin (queries+1) → Fin vertices
  fibers : ∀ l a, k * (univ.filter fun q => vertex l q = a).card ≤
    Fintype.card (Fin (queries+1))
  returns : Fin (rows+1) → Fin (queries+1) → Bool
  guess : Fin (rows+1) → Fin (queries+1) → Bool
  target : Fin (rows+1) → Fin (queries+1) → Bool

namespace Experiment
variable {k : ℕ} (z : Experiment k)

abbrev X := Fin (z.rows+1)
abbrev Q := Fin (z.queries+1)
abbrev Batch := Fin k → z.Q

def success (x : z.X) (q : z.Q) := z.returns x q && (z.guess x q == z.target x q)

def rate := mean fun x => density (z.success x)

def eligible (b : z.X × z.Batch) : Bool :=
  Load.regular z.vertex b.2 && decide (∀ j, z.returns b.1 (b.2 j) = true)

def pred (b : z.X × z.Batch) (i : Fin k) := z.guess b.1 (b.2 i)
def truth (b : z.X × z.Batch) (i : Fin k) := z.target b.1 (b.2 i)

theorem faithful : Faithful z.success (Load.regular z.vertex) z.eligible z.pred z.truth := by
  intro x qs good reg
  have h : ∀ i, z.returns x (qs i) = true ∧ z.guess x (qs i) = z.target x (qs i) := by
    intro i
    simpa [success] using good i
  exact ⟨by simp [eligible, reg, fun i => (h i).1], fun i => (h i).2⟩

def ideal (s : Finset (Fin k)) (x : z.X) (qs : z.Batch) : ℝ :=
  if z.eligible (x,qs) then
    (if Selector.small univ s then 0 else
      Selector.correlation (z.pred (x,qs)) (z.truth (x,qs)) s)
  else 0

def score (s : Finset (Fin k)) := mean fun x => mean (z.ideal s x)

/-- The only approximation required of a presentation is on each fixed
row and fixed tuple. There is no absolute value inside the tape average. -/
def Represented (D R C v : ℕ) : Prop :=
  ∀ s : Finset (Fin k), ¬ Selector.small univ s →
    ∃ p : Presentation z.X z.Batch k D R, ∀ x qs,
      |p.estimate (C*v^3) x qs - z.ideal s x qs| ≤ (58/100:ℝ)^k/8

theorem lower (hk : 16 ≤ k) (hs : (63/100:ℝ) ≤ z.rate) :
    3 * (58/100:ℝ)^k / 4 ≤ Selector.average univ z.score := by
  have h := selector_lower z.success (Load.regular z.vertex) z.eligible z.pred z.truth
    hk hs (fun x hx => Load.conditional z.vertex (z.success x) z.fibers
      (le_trans (by norm_num) hx)) z.faithful
  rw [← Selector.swap_averages] at h
  have he : Selector.selected univ univ weight z.eligible z.pred z.truth = z.score := by
    funext s
    exact selected_mean _ _ _ _
  rw [he] at h
  exact h

theorem upper {D R C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) (hp : z.Represented D R C v) :
    Selector.average univ z.score ≤ 5 * (58/100:ℝ)^k / 8 := by
  have hu : ∀ s, z.score s ≤ 5 * (58/100:ℝ)^k / 8 := by
    intro s
    by_cases small : Selector.small univ s
    · have hzero : z.score s = 0 := by simp [score, ideal, small, mean]
      rw [hzero]
      positivity
    obtain ⟨p, h⟩ := hp s small
    exact p.compare hk hR hv budget (z.ideal s) h
  rw [Selector.average, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem rate_lt {D R C v : ℕ} (hk : 16 ≤ k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) (hp : z.Represented D R C v) :
    z.rate < 63/100 := by
  by_contra! h
  have hpos : 0 < (58/100:ℝ)^k := by positivity
  linarith only [hpos, z.lower hk h, z.upper (by omega) hR hv budget hp]

end Experiment
end RangeParity
