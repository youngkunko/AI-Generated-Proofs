import RangeParity.TermIndex
import RangeParity.SignedTree
import RangeParity.Broadcast
import RangeParity.Certified
import RangeParity.ReplayTrials

/-! Recover the original certificate type, including its choice of
polynomial and finite index type. The hidden sign is used only in analysis. -/
noncomputable section
namespace RangeParity
open CompiledMask Finset MaskImplementation Moment Real
variable {k v D C : ℕ}

theorem fixed_filter (hk : 0 < k) (hv : 0 < v) :
    let N := k * (v^2)^2
    let J := k * v^2
    ∃ F : FilterData k v, F.P = fun e : ℕ => (Damping.P N J).eval (e:ℝ) := by
  intro N J
  let d := 165 * (k * v^3)
  have hj : 0 < J := by unfold J; positivity
  have hjn : J ≤ N := Nat.mul_le_mul_left k
    (le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (by positivity : v^2 ≠ 0)) (by decide : 2 ≠ (0:ℕ)))
  have root : √((N:ℝ)*J) = ((k * v^3:ℕ):ℝ) := by
    rw [← Nat.cast_mul, show N*J = (k*v^3)^2 from Scale.budget_product k v, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
  have deg := Damping.total_degree hj hjn
  rw [root] at deg
  have hd : J + ∑ i ∈ Finset.range (Damping.layers N J), Damping.degreeAt N J i ≤ d := by
    unfold d
    exact_mod_cast deg
  have h : CoeffNorm.Cost N (Damping.P N J) d (exp (993 * ((k*v^3:ℕ):ℝ))) :=
    (CoeffNorm.expansion hj hjn).relax hd (by rw [root])
  obtain ⟨I, f, c, r, ex, hdeg, hb⟩ := h
  exact ⟨⟨I, c, r, fun e : ℕ => (Damping.P N J).eval (e:ℝ), ex, hdeg, hb,
    fun t => Damping.polynomial_correct t hj⟩, rfl⟩

namespace Broadcast
variable {b : Experiment k} (z : Broadcast b D C v) (F : FilterData k v)
    (s : Finset (Fin k)) (hs : ¬ Selector.small univ s)

def weight (x : b.X) (qs : b.Batch) :=
  if Load.regular b.vertex qs then z.character s x qs else 0

theorem weight_bound (x : b.X) (qs : b.Batch) : |z.weight s x qs| ≤ 1 := by
  unfold weight
  split
  · exact (z.unit s x qs).le
  · norm_num

include hs in
theorem weight_correct (x : b.X) (qs : b.Batch) :
    z.weight s x qs * ((z.prog s x qs).tree (z.dict x)).ideal = b.ideal s x qs := by
  unfold weight
  split
  · rw [mul_comm]
    exact z.correct s hs x qs (by assumption)
  · rename_i h
    simp [Bool.eq_false_iff.mpr h, Experiment.ideal, Experiment.eligible]

def active (x : b.X) := (Encoding.support (z.dict x)).toList

theorem tape (hk : 0 < k) (hv : 0 < v) (x : b.X) (qs : b.Batch) :
    z.weight s x qs * Mask.expect z.p (z.active x)
      (capped z.cap (decoder z.p (z.dict x) F.terms F.c (F.plan (z.prog s x qs)))) =
      (z.present F s hs).estimate (C*v^3) x qs := by
  unfold Presentation.estimate
  rw [← mean_equiv (enum z.Seed)]
  simp_rw [z.output F s hs hk hv]
  have eqn : Mask.expect z.p (z.active x) (z.sampleValue F s x qs) =
      mean (fun t : z.Seed => z.sampleValue F s x qs (z.draw x t)) := by
    have h := Mask.uniform_seed (0 : Fin (z.digits+1))
      (show (z.active x).Nodup from nodup_toList _) (z.sampleValue F s x qs)
    rw [show (z.active x).toFinset = Encoding.support (z.dict x) by simp [active]] at h
    exact h.symm
  have eq' : z.sampleValue F s x qs =
      capped z.cap (decoder z.p (z.dict x) F.terms F.c (F.plan (z.prog s x qs))) :=
    funext (fun _ => F.read_eq _ _ _ _ _)
  rw [← eq', eqn, ← mean_mul]
  congr 1
  funext t
  unfold weight
  split <;> ring

theorem expansion (hk : 0 < k) (hv : 0 < v)
    (hF : F.P = fun e : ℕ => (Damping.P (N k v) (J k v)).eval (e:ℝ))
    (x : b.X) (qs : b.Batch) :
    Nonempty (SecondMask.Expansion k v (b.ideal s x qs)
      ((z.present F s hs).estimate (C*v^3) x qs)) := by
  let t := z.prog s x qs
  let a := z.weight s x qs
  have ht := z.budget s x qs
  have ha : |a| ≤ 1 := z.weight_bound s x qs
  refine ⟨{
    tree := (t.tree (z.dict x)).scale a
    depth := by rw [Branches.Tree.scale_depth]; exact ht.1
    needed := Branches.Tree.scale_budget _ _ ht.2.2
    bounded := Branches.Tree.scale_bounded _ _ ha ht.2.1
    ideal := by rw [Branches.Tree.scale_ideal]; exact z.weight_correct s hs x qs
    p := z.p
    pos := z.hp
    prob := z.prob
    addresses := z.a
    words := z.w
    count := F.terms.card
    xs := z.active x
    nodup := nodup_toList _
    mem := z.dict x
    support := by intro i hi; simpa [active] using hi
    coeff := fun i => a * TermIndex.coeff F.terms F.c i
    plans := TermIndex.plans F.terms (F.plan t)
    d := J k v + deg k v
    budget := z.cap
    L := CompiledMask.mass k v
    nonneg := (exp_pos _).le
    requests := TermIndex.requests _ _ (F.requests _ _)
    values := TermIndex.values _ _ (fun _ _ => t.values _ _ _ _ ht.2.1)
    mass := ?_
    expand := ?_
    tape := ?_
    slack := by simpa only [active, length_toList] using z.room x }⟩
  · refine le_trans (b := ∑ i, |TermIndex.coeff F.terms F.c i|) ?_
      (TermIndex.mass _ _ (F.total hk hv))
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  · rw [TermIndex.scaled_sum, Branches.Tree.scale_eval]
    have he := t.expand (z.dict x) (positions k v) (J k v) univ F.coeff F.pos F.P
      (nodup_toList _) (by rw [len]; exact ht.1) F.expansion
    rw [hF] at he
    exact congrArg (a * ·) he
  · rw [TermIndex.scaled_tape]
    exact z.tape F s hs hk hv x qs

end Broadcast

namespace Run
open FirstMask
variable {Ω : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω ℕ E)

/-- An operational replay and a public single-query program for each relevant epoch. -/
structure Epoch (i v C : ℕ) where
  k : ℕ
  hk : 16 ≤ k
  replay : ReplayData k (v^2)
  index : replay.TrialMap z i
  protocol : Broadcast replay.experiment E.card C v

theorem certificates_of_epochs
    (data : ∀ v : ℕ, 0 < v → 4*16384*(C+1)*v^3 ≤ E.card →
      ∀ i ∈ E, Nonempty (z.Epoch i v C)) :
    z.HasCertificates 16384 C := by
  intro v hv small i hi
  obtain ⟨e⟩ := data v hv small i hi
  refine ⟨e.k, e.hk, e.replay.experiment, ⟨e.index.toCoupling⟩, ?_⟩
  have hk := lt_of_lt_of_le (by decide : 0 < 16) e.hk
  obtain ⟨G, hG⟩ := fixed_filter hk hv
  intro s hs
  exact ⟨e.protocol.present G s hs, e.protocol.expansion G s hs hk hv hG⟩

end Run
end RangeParity
