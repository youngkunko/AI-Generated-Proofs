import RangeParity.Compile
import RangeParity.Experiment

/-!
# From individual query programs to a batch sign

Each position receives its own selector bit. Unselected positions still execute
their query and can reject the entire batch. The public program has no access
to the hidden labels or the complete dictionary.
-/
noncomputable section
namespace RangeParity.Compile
open Finset
variable {k : ℕ} {A V : Type}
variable (b : Experiment k) (s : Finset (Fin k)) (ts : Bool → b.Q → Program A V)
  (qs : b.Batch)

/-- Run every coordinate in a fixed order, initializing each program afresh. -/
def batchProgram : Program A V :=
  Program.publicProgram ((univ : Finset (Fin k)).toList.map
    (fun j => ts (decide (j ∈ s)) (qs j)))

theorem batchProgram_within (mem : A → Option V) (v : ℕ)
    (h : ∀ flag q, Program.Within mem ((v^2)^2) (v^2) (ts flag q)) :
    Program.Within mem (k*(v^2)^2) (k*v^2) (batchProgram b s ts qs) := by
  let ps := (univ : Finset (Fin k)).toList.map (fun j => ts (decide (j ∈ s)) (qs j))
  have hlen : ps.length = k := by simp [ps]
  have hp : ∀ t ∈ ps, Program.Within mem ((v^2)^2) (v^2) t := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact h _ _
  simpa only [hlen] using Program.publicProgram_within ps mem ((v^2)^2) (v^2) hp

/-- The sign uses only the predicted answers and the public outside contribution.
The hidden-label character is applied separately in the presentation. -/
theorem batchProgram_ideal (outside : b.Q → Bool) (mem : A → Option V) (x : b.X)
    (h : ∀ flag q, ((ts flag q).tree mem).ideal =
      if b.returns x q then
        (if flag then Selector.sign (b.guess x q) * Selector.sign (outside q) else 1)
      else 0) :
    ((batchProgram b s ts qs).tree mem).ideal =
      if (∀ j, b.returns x (qs j) = true) then
        Selector.correlation (b.pred (x,qs)) (outside ∘ qs) s
      else 0 := by
  rw [batchProgram, Program.publicProgram_ideal, List.map_map, Finset.prod_map_toList]
  simp only [Function.comp_apply, h, decide_eq_true_eq]
  by_cases hr : ∀ j, b.returns x (qs j) = true
  · simp only [hr, if_true, Selector.correlation, Experiment.pred, Function.comp_apply]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_filter]
    simp
  · rw [if_neg hr]
    obtain ⟨j,hj⟩ := not_forall.mp hr
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

end RangeParity.Compile
