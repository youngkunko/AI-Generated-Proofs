import RangeParity.ManyQueries
import RangeParity.Presentation

/-!
# Uniform resampling and the cost of a marked query

A single table contains the independent queries of the entire run. Swapping
one entry with an extra draw preserves uniform measure, and leaves the state
preceding the marked invocation unchanged. The cost calculation uses all
invocations in the second half of the run, with no restriction on outcomes.
-/

noncomputable section
namespace RangeParity.ManyQueries
open Geometry Execution Moment Finset

variable {A V R J : Type} {N L : ℕ}

abbrev Matrix (N L : ℕ) (J : Type) := (Fin (2*N) × Fin L) → J

def queries (raw : J → Point) (Y : Matrix N L J) : Queries := fun r j =>
  if h : r < 2*N ∧ j < L then raw (Y (⟨r,h.1⟩,⟨j,h.2⟩)) else (0,0)

@[simp] theorem queries_at (raw : J → Point) (Y : Matrix N L J)
    (r : Fin (2*N)) (j : Fin L) :
    queries raw Y r.val j.val = raw (Y (r,j)) := by
  simp [queries, r.isLt, j.isLt]

private def swapCell (r : Fin (2*N)) (j : Fin L) :
    Matrix N L J × J ≃ Matrix N L J × J :=
  let f := fun p : Matrix N L J × J => (Function.update p.1 (r,j) p.2, p.1 (r,j))
  let h : Function.Involutive f := by
    intro p
    simp [f, Function.update_idem, Function.update_eq_self]
  ⟨f, f, h, h⟩

variable [DecidableEq A] (M : Machine A V R) (s : Stream) (raw : J → Point)

private theorem update_run (Y : Matrix N L J) (r : Fin (2*N)) (j : Fin L) (q : J) :
    queryRun M s L (queries raw (Function.update Y (r,j) q)) r.val j.val (raw q) =
      queryRun M s L (queries raw Y) r.val j.val (raw q) := by
  apply queryRun_congr
  intro a k h
  unfold queries
  split
  · rename_i ha
    have hn : ((⟨a,ha.1⟩, ⟨k,ha.2⟩) : Fin (2*N) × Fin L) ≠ (r,j) := by
      intro he
      have h1 : a = r.val := congrArg (fun z => z.1.val) he
      have h2 : k = j.val := congrArg (fun z => z.2.val) he
      omega
    rw [Function.update_of_ne hn]
  · rfl

/-- Every real-valued statistic of the marked input and its entire trace,
answer and output register has the same mean under a fresh draw. -/
theorem resample [Fintype J] [Nonempty J] (r : Fin (2*N)) (j : Fin L)
    (g : J → (Replay.Trace A V × (Bool × R)) → ℝ) :
    mean (fun Y : Matrix N L J => mean (fun q =>
      g q (queryRun M s L (queries raw Y) r.val j.val (raw q)))) =
    mean (fun Y : Matrix N L J =>
      g (Y (r,j)) (queryRun M s L (queries raw Y) r.val j.val (raw (Y (r,j))))) := by
  let f := fun p : Matrix N L J × J =>
    g (p.1 (r,j)) (queryRun M s L (queries raw p.1) r.val j.val (raw (p.1 (r,j))))
  have he := mean_equiv (swapCell r j) f
  rw [Batching.joint_mean, Batching.joint_mean f] at he
  simpa only [f, swapCell, Equiv.coe_fn_mk, Function.update_self, update_run, mean_const] using he

/-- Average over a uniform column and a uniform round in the second half. -/
theorem marked_cost [NeZero L] [NeZero N] (qs : Queries) :
    mean (fun j : Fin L => mean (fun t : Fin N =>
      (queryCost M s L qs (N+t.val) j.val (qs (N+t.val) j.val) : ℝ))) ≤
        ((start M s L qs (2*N)).cost : ℝ) / ((N : ℝ)*L) := by
  let c := fun r j => queryCost M s L qs r j (qs r j)
  have hsum : (∑ j : Fin L, ∑ t : Fin N, c (N+t.val) j.val) ≤
      (start M s L qs (2*N)).cost := by
    apply LE.le.trans _ (sum_queryCost_le M s L qs (2*N))
    rw [Finset.sum_comm, two_mul, Finset.sum_range_add]
    apply LE.le.trans _ (Nat.le_add_left _ _)
    apply le_of_eq
    exact (Fin.sum_univ_eq_sum_range (fun t => ∑ j : Fin L, c (N+t) j.val) N).trans
      (Finset.sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range (c (N+t)) L)
  simp only [mean, Fintype.card_fin, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm ((L : ℝ)⁻¹), ← mul_inv, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hsum

end RangeParity.ManyQueries

