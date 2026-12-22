import RangeParity.MachineBound
import RangeParity.QueryAverage
import RangeParity.Randomized

/-! # Persistent interleaved queries

Every round performs L deposits and L queries. Expose a random query
column. The other queries are simulated, including all their writes.
The marked coordinate can be independently resampled by a bijection.
-/
noncomputable section
namespace RangeParity.Online.Params
open Finset Moment Execution Geometry WindowCost
namespace MQ
open ManyQueries
variable (p : Params) {A V : ℕ} (M : p.Algorithm A V)

theorem lp : 0 < p.L := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) p.dpos)
instance : NeZero p.L := ⟨(lp p).ne'⟩
abbrev Book := Matrix p.N p.L p.Ask
abbrev Tape := Fin p.L × Book p
abbrev Ret := Replay.Trace (Fin A) (Fin V) × (Bool × Fin (2^p.W))
def plain (X : p.Table) := p.stream (σ := Unit) (fun _ _ => none) ((),X)
def zeros : p.Table := fun _ => false

def machine (y : Tape p) : p.Algorithm A V :=
  focus M (plain p (zeros p)) p.L (queries p.raw y.2) y.1
def other (y : Tape p) (r : ℕ) := some (queries p.raw y.2 r y.1)

def mark (t : p.Mark) : Fin (2*p.N) := ⟨p.focal t, by have := t.isLt; unfold focal; omega⟩

theorem same (j : Fin p.L) (Y : Book p) (X : p.Table) :
    machine p M (j,Y) = focus M (plain p X) p.L (queries p.raw Y) j :=
  focus_congr M p.L (s := plain p (zeros p)) (t := plain p X)
    (qs := queries p.raw Y) (ys := queries p.raw Y) rfl rfl rfl (fun _ _ _ => rfl)

theorem live (X : p.Table) : 0 < (plain p X).ℓ := lp p
theorem round_len (X : p.Table) (r : ℕ) :
    ((plain p X).ds r).length = (plain p X).ℓ := CyclicSchedule.round_length _ _ _

def invocation (x : p.Hist (Tape p)) (q : p.Ask) : Ret p (A := A) (V := V) :=
  (machine p M x.1.1).queryRun (p.stream (other p) x.1) (p.focal x.2) (p.raw q)

theorem invocation_eq (j : Fin p.L) (Y : Book p) (X : p.Table) (t : p.Mark) (q : p.Ask) :
    invocation p M (((j,Y),X),t) q =
      queryRun M (plain p X) p.L (queries p.raw Y) (p.focal t) j (p.raw q) := by
  change (machine p M (j,Y)).queryRun (column (plain p X) (queries p.raw Y) j)
    (p.focal t) (p.raw q) = _
  rw [same]
  exact focus_queryRun _ _ _ _ j.isLt (live p X) (round_len p X) _ _

def work (X : p.Table) (Y : Book p) :=
  (start M (plain p X) p.L (queries p.raw Y) (2*p.N)).cost
def total := mean fun X => mean (fun Y => (work p M X Y : ℝ))

theorem work_le (j : Fin p.L) (Y : Book p) (X : p.Table) :
    p.used (machine p M) (other p) ((j,Y),X) (2*p.N) ≤ work p M X Y := by
  change ((machine p M (j,Y)).start (column (plain p X) (queries p.raw Y) j)
    (2*p.N)).cost ≤ _
  rw [same]
  exact focus_work _ _ _ _ j.isLt (live p X) (round_len p X) _

theorem total_le : p.totalCost (machine p M) (other p) ≤ total p M := by
  unfold totalCost total
  rw [Batching.joint_mean, Batching.joint_mean]
  refine (mean_mono (fun j => mean_mono (fun Y => mean_mono
    (fun X => Nat.cast_le.mpr (work_le p M j Y X) : ∀ X, _ ≤ (_ : ℝ))))).trans_eq ?_
  rw [mean_const]
  exact mean_comm _

def actualRun (X : p.Table) (Y : Book p) (j : Fin p.L) (t : p.Mark) :=
  queryRun M (plain p X) p.L (queries p.raw Y) (p.focal t) j (p.raw (Y (mark p t,j)))

/-- The real marked execution, averaged over the unconditioned table of
queries. The permutation of the averaging order also covers failed runs. -/
def score (g : p.Table → p.Mark → p.Ask → Ret p (A := A) (V := V) → ℝ) :=
  mean fun X => mean fun Y : Book p => mean fun j : Fin p.L => mean fun t : p.Mark =>
    g X t (Y (mark p t,j)) (actualRun p M X Y j t)

theorem average (g : p.Table → p.Mark → p.Ask → Ret p (A := A) (V := V) → ℝ) :
    mean (fun y : p.Hist (Tape p) × p.Ask =>
      g y.1.1.2 y.1.2 y.2 (invocation p M y.1 y.2)) = score p M g := by
  let swap : p.Hist (Tape p) ≃ p.Table × Book p × Fin p.L × p.Mark :=
    { toFun := fun y => (y.1.2,y.1.1.2,y.1.1.1,y.2)
      invFun := fun y => (((y.2.2.1,y.2.1),y.1),y.2.2.2)
      left_inv := by intro y; rfl
      right_inv := by intro y; rfl }
  rw [Batching.joint_mean, ← mean_equiv swap.symm]
  simp only [Batching.joint_mean, swap, Equiv.coe_fn_symm_mk, invocation_eq, score]
  apply congrArg mean
  funext X
  rw [mean_comm (X := Book p) (Y := Fin p.L), mean_comm (X := Book p) (Y := Fin p.L)]
  apply congrArg mean
  funext j
  rw [mean_comm (X := Book p) (Y := p.Mark), mean_comm (X := Book p) (Y := p.Mark)]
  apply congrArg mean
  funext t
  exact resample M (plain p X) p.raw (mark p t) j (g X t)

def accuracy := score p M fun X t q r => if r.2.1 = p.truth X t q then 1 else 0
def marked := score p M fun _ _ _ r => r.1.length

theorem accuracy_eq : p.accuracy (machine p M) (other p) = accuracy p M := by
  unfold Params.accuracy Params.success
  simp only [decide_eq_true_eq]
  exact average p M (fun X t q r => if r.2.1 = p.truth X t q then 1 else 0)

theorem cost_eq : p.queryCost (machine p M) (other p) = marked p M :=
  average p M (fun _ _ _ r => r.1.length)

theorem marked_le : marked p M ≤ total p M / ((p.N:ℝ)*p.L) := by
  unfold marked score total
  rw [div_eq_mul_inv, ← avg_right]
  apply mean_mono
  intro X
  rw [← avg_right]
  apply mean_mono
  intro Y
  have h := marked_cost (N := p.N) (L := p.L) M (plain p X) (queries p.raw Y)
  rw [div_eq_mul_inv] at h
  have hh : ∀ t : p.Mark, ∀ j : Fin p.L, queries p.raw Y (p.N+t.val) j.val =
      p.raw (Y (mark p t,j)) := fun t j => queries_at p.raw Y (mark p t) j
  simp only [hh] at h
  exact h

/-- Expected total probes on an execution of 2N rounds with 4L point
insertions followed by L queries in every round. -/
def expected {T : Type} [Fintype T] (μ : Law T) (F : T → p.Algorithm A V) :=
  μ.avg (fun t => total p (F t))

private theorem combine {N L W U C R : ℝ} (hn : 0 < N) (hl : 0 < L) (hw : 1 ≤ W)
    (hlw : L ≤ W) (hu : 0 ≤ U) (hc : C ≤ U) (hr : R ≤ U / (N * L)) :
    R + 3 * (2 * (2 * C / (N * W)) + 1) / W ≤ 13 * (U / (N*L)) + 15 := by
  have hw' : 0 < W := by linarith
  have ha : C / (N*W) ≤ U / (N*L) :=
    (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left hu (by positivity) (mul_le_mul_of_nonneg_left hlw hn.le))
  have hz := div_nonneg hu (mul_pos hn hl).le
  have h : 3 * (2 * (2 * C / (N * W)) + 1) / W ≤ 12*(U/(N*L)) + 3 := by
    rw [div_le_iff₀ hw']
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 12*(U/(N*L)) + 3) hw)
    rw [mul_div_assoc]
    linarith
  linarith

variable {T : Type} [Fintype T] (μ : Law T) (F : T → p.Algorithm A V)
theorem total_nonneg : 0 ≤ expected p μ F := by
  apply μ.avg_nonneg
  intro t
  unfold total mean
  positivity

theorem randomized (pair : A*V+1 ≤ 2^p.W)
    (ha : (2:ℝ)/3 ≤ μ.avg (fun t => accuracy p (F t))) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 600 * (200 * (K:ℝ) *
      (13 * (expected p μ F / ((p.N:ℝ)*p.L)) + 15)) := by
  have hs : (2:ℝ)/3 ≤ μ.avg (fun t => p.accuracy (machine p (F t)) (other p)) := by
    simp_rw [accuracy_eq]
    exact ha
  have h := p.randomized_tradeoff μ (fun t => machine p (F t)) (fun _ => other p) pair hs
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by positivity)) (by norm_num))
  refine combine (by exact_mod_cast p.npos) (by exact_mod_cast lp p)
    (by exact_mod_cast le_trans (by decide : 1 ≤ 2) p.wide)
    (by exact_mod_cast p.fits) (total_nonneg p μ F)
    (μ.avg_mono fun t => total_le p (F t)) ?_
  unfold expected
  rw [← μ.avg_div]
  exact μ.avg_mono (fun t => (cost_eq p (F t)).trans_le (marked_le p (F t)))

theorem of_pointwise
    (ha : ∀ X Y j t, (2:ℝ)/3 ≤ μ.avg (fun r =>
      if (actualRun p (F r) X Y j t).2.1 = p.truth X t (Y (mark p t,j)) then 1 else 0)) :
    (2:ℝ)/3 ≤ μ.avg (fun r => accuracy p (F r)) := by
  unfold accuracy score
  simp_rw [μ.avg_mean]
  have below {U : Type} [Fintype U] [Nonempty U] {f : U → ℝ}
      (h : ∀ u, 2/3 ≤ f u) : 2/3 ≤ mean f :=
    (mean_const _).symm.le.trans (mean_mono h)
  exact below (fun X => below (fun Y => below (fun j => below (fun t => ha X Y j t))))

end MQ
end RangeParity.Online.Params
