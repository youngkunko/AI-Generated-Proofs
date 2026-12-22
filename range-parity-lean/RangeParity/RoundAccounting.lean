import RangeParity.Execution
import RangeParity.WindowCost

/-!
# Charging a complete run and averaging over tapes

A round is charged its actual increase in the machine's probe counter.
Summing these increases gives the exact costs between cuts. The averaging
lemmas allow arbitrary real weights on finitely many tapes, including zero.
-/

noncomputable section
namespace RangeParity
open Finset Moment

namespace Execution.Machine
variable {A V R : Type} [DecidableEq A] (M : Machine A V R) (s : Stream)

def stepCost (j : ℕ) : ℝ := ((M.start s (j+1)).cost - (M.start s j).cost : ℕ)

theorem step_nonneg (j : ℕ) : 0 ≤ M.stepCost s j := Nat.cast_nonneg _

theorem sum_steps {l h : ℕ} (hle : l ≤ h) :
    (∑ r ∈ Ico l h, M.stepCost s r) = ((M.start s h).cost - (M.start s l).cost : ℕ) := by
  induction h, hle using Nat.le_induction with
  | base => simp
  | succ h hle ih =>
    rw [sum_Ico_succ_top hle, ih, stepCost]
    have h₁ := M.start_mono s hle
    have h₂ := M.start_mono s (Nat.le_succ h)
    rw [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub (h₁.trans h₂)]
    ring

theorem total_steps (N : ℕ) :
    WindowCost.total N (M.stepCost s) = (M.start s (2*N)).cost := by
  rw [WindowCost.total, ← Nat.Ico_zero_eq_range, M.sum_steps s (Nat.zero_le _),
    M.start_zero, Nat.sub_zero]

theorem query_le_step {j : ℕ} {q : Geometry.Point} (h : s.qs j = some q) :
    (M.queryCost s j q : ℝ) ≤ M.stepCost s j := by
  apply Nat.cast_le.mpr
  rw [M.query_charge s h]
  have hc := (M.before_focal s j).1
  omega

theorem mean_window (N B i : ℕ) :
    mean (fun t : Fin N =>
      ((M.start s (WindowCost.stop t - WindowCost.offset B i)).cost -
        (M.start s (WindowCost.stop t - WindowCost.offset B i - WindowCost.size B i)).cost : ℕ)) ≤
      (WindowCost.size B i : ℝ) * (M.start s (2*N)).cost / N := by
  have h := WindowCost.mean_window N B i (M.stepCost s) (M.step_nonneg s)
  rw [M.total_steps s] at h
  refine (le_of_eq ?_).trans h
  apply congrArg mean
  funext t
  exact (M.sum_steps s (Nat.sub_le _ _)).symm

theorem mean_later (N : ℕ) {B : ℕ} (hB : 2 ≤ B) (i : ℕ) :
    mean (fun t : Fin N =>
      ((M.start s (WindowCost.stop t)).cost -
        (M.start s (WindowCost.stop t - WindowCost.offset B i)).cost : ℕ)) * B ≤
      2 * (WindowCost.size B i : ℝ) * (M.start s (2*N)).cost / N := by
  have h := WindowCost.mean_later N hB i (M.stepCost s) (M.step_nonneg s)
  rw [M.total_steps s] at h
  refine (le_of_eq ?_).trans h
  apply congrArg (fun x : ℝ => x * B)
  apply congrArg mean
  funext t
  exact (M.sum_steps s (Nat.sub_le _ _)).symm

end Execution.Machine

namespace Law
variable {T X : Type} [Fintype T] (μ : Law T)

theorem avg_const (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_add (f g : T → ℝ) :
    μ.avg (fun t => f t + g t) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : T → ℝ) :
    μ.avg (fun t => f t - g t) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (f : T → ℝ) (c : ℝ) :
    μ.avg (fun t => f t * c) = μ.avg f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem mul_avg (c : ℝ) (f : T → ℝ) :
    μ.avg (fun t => c * f t) = c * μ.avg f := by
  simp only [avg, mul_sum, mul_left_comm]

theorem avg_div (f : T → ℝ) (c : ℝ) :
    μ.avg (fun t => f t / c) = μ.avg f / c := by
  simpa only [div_eq_mul_inv] using μ.avg_mul f c⁻¹

theorem avg_mono_support {f g : T → ℝ} (h : ∀ t, 0 < μ.w t → f t ≤ g t) :
    μ.avg f ≤ μ.avg g := by
  apply sum_le_sum
  intro t _
  rcases (μ.nonneg t).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h t hp) hp.le

theorem avg_mono {f g : T → ℝ} (h : ∀ t, f t ≤ g t) : μ.avg f ≤ μ.avg g :=
  μ.avg_mono_support (fun t _ => h t)

theorem avg_nonneg {f : T → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ μ.avg f :=
  sum_nonneg fun t _ => mul_nonneg (μ.nonneg t) (h t)

theorem avg_comm [Fintype X] (ν : Law X) (f : T → X → ℝ) :
    μ.avg (fun t => ν.avg (f t)) = ν.avg (fun x => μ.avg (fun t => f t x)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem avg_mean [Fintype X] (f : T → X → ℝ) :
    μ.avg (fun t => mean (f t)) = mean (fun x => μ.avg (fun t => f t x)) := by
  simp only [mean, avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- A cost overrun indicator. We use a strict comparison so that the
zero-mean case works even if a tape of weight zero is arbitrarily costly. -/
def over (k : ℝ) (f : T → ℝ) (t : T) : ℝ :=
  if k * μ.avg f < f t then 1 else 0

theorem markov_factor {k : ℝ} (hk : 0 < k) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) :
    μ.avg (μ.over k f) ≤ 1/k := by
  rcases (μ.avg_nonneg hf).eq_or_lt with hz | hp
  · have h : μ.avg (μ.over k f) ≤ μ.avg (fun _ => 0) := by
      apply μ.avg_mono_support
      intro t ht
      have he : μ.w t * f t ≤ μ.avg f :=
        single_le_sum (f := fun x => μ.w x * f x)
          (fun x _ => mul_nonneg (μ.nonneg x) (hf x)) (mem_univ t)
      have h0 : f t ≤ 0 := by
        by_contra! h
        exact (not_lt.mpr (he.trans hz.ge)) (mul_pos ht h)
      simp [over, ← hz, not_lt.mpr h0]
    rw [μ.avg_const] at h
    exact h.trans (by positivity)
  · have h : μ.avg (fun t => μ.over k f t * (k * μ.avg f)) ≤ μ.avg f := by
      apply μ.avg_mono
      intro t
      unfold over
      split
      · rename_i h
        exact (one_mul _).le.trans h.le
      · rw [zero_mul]
        exact hf t
    rw [μ.avg_mul, ← mul_assoc] at h
    apply (le_div_iff₀ hk).mpr
    exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) hp

/-- One positive-weight tape achieves the amplified accuracy target and
both cost bounds simultaneously. No independence between costs is used. -/
theorem choose_tape {accuracy focal full : T → ℝ}
    (ha : ∀ t, accuracy t ≤ 1) (hq : ∀ t, 0 ≤ focal t) (hw : ∀ t, 0 ≤ full t)
    (h : 20/27 ≤ μ.avg accuracy) :
    ∃ t, 0 < μ.w t ∧ 17/25 ≤ accuracy t ∧
      focal t ≤ 20 * μ.avg focal ∧ full t ≤ 20 * μ.avg full := by
  by_contra hn
  have hb : μ.avg (fun _ => 1) ≤ μ.avg (fun t =>
      (1 - accuracy t) * (25/8) + μ.over 20 focal t + μ.over 20 full t) := by
    apply μ.avg_mono_support
    intro t ht
    have hat := ha t
    have hc : 0 ≤ (1 - accuracy t) * (25/8) :=
      mul_nonneg (sub_nonneg.mpr hat) (by norm_num)
    unfold over
    split
    · split <;> linarith
    · rename_i hf
      split
      · linarith
      · rename_i hg
        have hn' : ¬ 17/25 ≤ accuracy t := fun hh =>
          hn ⟨t,ht,hh,not_lt.mp hf,not_lt.mp hg⟩
        linarith
  rw [μ.avg_const, μ.avg_add, μ.avg_add, μ.avg_mul, μ.avg_sub, μ.avg_const] at hb
  linarith only [hb,h,μ.markov_factor (by norm_num : (0:ℝ) < 20) hq,
    μ.markov_factor (by norm_num : (0:ℝ) < 20) hw]

/-- Alternatively, average the deterministic lower bound directly. On
each tape the nonnegative cost pays at least L times (3 accuracy − 2).
Amplified mean accuracy makes the mean of this factor at least 2/9. -/
theorem weighted_lower {L : ℝ} {accuracy cost : T → ℝ} (hL : 0 ≤ L)
    (ha : ∀ t, accuracy t ≤ 1) (hc : ∀ t, 0 ≤ cost t)
    (hm : 20/27 ≤ μ.avg accuracy)
    (det : ∀ t, 0 < μ.w t → 2/3 ≤ accuracy t → L ≤ cost t) :
    L ≤ 9/2 * μ.avg cost := by
  have hb : μ.avg (fun t => L * (3 * accuracy t - 2)) ≤ μ.avg cost := by
    apply μ.avg_mono_support
    intro t ht
    by_cases h : 2/3 ≤ accuracy t
    · exact (mul_le_of_le_one_right hL (by linarith [ha t])).trans (det t ht h)
    · exact (mul_nonpos_of_nonneg_of_nonpos hL (by linarith)).trans (hc t)
  rw [μ.mul_avg, μ.avg_sub, μ.mul_avg, μ.avg_const] at hb
  have he := mul_le_mul_of_nonneg_left hm hL
  linarith only [hb,he]

/-- Three independent draws from an arbitrary finite tape distribution. -/
def triple : Law (T × T × T) where
  w t := μ.w t.1 * μ.w t.2.1 * μ.w t.2.2
  nonneg t := mul_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) (μ.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, μ.total, mul_one]

theorem triple_avg (f : T × T × T → ℝ) :
    μ.triple.avg f = μ.avg (fun x => μ.avg (fun y => μ.avg (fun z => f (x,y,z)))) := by
  simp only [avg, triple, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem triple_cost (f : T → ℝ) :
    μ.triple.avg (fun t => f t.1 + f t.2.1 + f t.2.2) = 3 * μ.avg f := by
  rw [μ.triple_avg]
  simp only [μ.avg_add, μ.avg_const]
  ring

def majority (b : T → Bool) (t : T × T × T) : Bool :=
  let x := b t.1
  let y := b t.2.1
  let z := b t.2.2
  (x && y) || (x && z) || (y && z)

def rate (b : T → Bool) := μ.avg (fun t => if b t then 1 else 0)

theorem rate_le (b : T → Bool) : μ.rate b ≤ 1 := by
  refine (μ.avg_mono (g := fun _ => 1) ?_).trans (μ.avg_const 1).le
  intro t
  split <;> norm_num

theorem majority_rate (b : T → Bool) :
    μ.triple.rate (majority b) = 3 * μ.rate b ^ 2 - 2 * μ.rate b ^ 3 := by
  let f := fun t => if b t then (1:ℝ) else 0
  have he (x y z : T) :
      (if majority b (x,y,z) then (1:ℝ) else 0) =
      f x * f y + f x * f z + f y * f z - 2 * f x * f y * f z := by
    cases hx : b x <;> cases hy : b y <;> cases hz : b z <;>
      norm_num [majority,f,hx,hy,hz]
  unfold rate
  rw [μ.triple_avg]
  simp only [he,μ.avg_sub,μ.avg_add,μ.avg_const,μ.mul_avg,μ.avg_mul]
  change _ = 3 * μ.avg f ^ 2 - 2 * μ.avg f ^ 3
  ring

theorem amplify {b : T → Bool} (h : 2/3 ≤ μ.rate b) :
    20/27 ≤ μ.triple.rate (majority b) := by
  rw [μ.majority_rate]
  have hp := μ.rate_le b
  have h0 : 0 ≤ μ.rate b := by linarith
  have he : 0 ≤ -2 * μ.rate b ^ 2 + 5/3 * μ.rate b + 10/9 := by
    nlinarith [mul_le_of_le_one_right h0 hp]
  linarith only [mul_nonneg (sub_nonneg.mpr h) he]

variable [Fintype X] [Nonempty X]

/-- Input order is kept outside the tape distribution. Common tapes are
used for all inputs and both costs. -/
def majorityAccuracy (b : T → X → Bool) (t : T × T × T) :=
  mean fun x => if majority (fun r => b r x) t then (1:ℝ) else 0

theorem majority_mean {b : T → X → Bool} (h : ∀ x, 2/3 ≤ μ.rate (fun t => b t x)) :
    20/27 ≤ μ.triple.avg (majorityAccuracy b) := by
  unfold majorityAccuracy
  rw [μ.triple.avg_mean]
  refine (mean_const (X := X) (20/27)).ge.trans (mean_mono ?_)
  exact fun x => μ.amplify (h x)

def tripleCost (f : T → ℝ) (t : T × T × T) := f t.1 + f t.2.1 + f t.2.2

/-- Simultaneous tape fixing from pointwise correctness before amplification.
Here focal and full are costs of one copy, each already averaged over inputs. -/
theorem choose_triple {b : T → X → Bool} {focal full : T → ℝ}
    (h : ∀ x, 2/3 ≤ μ.rate (fun t => b t x))
    (hq : ∀ t, 0 ≤ focal t) (hw : ∀ t, 0 ≤ full t) :
    ∃ t, 0 < μ.triple.w t ∧ 2/3 ≤ majorityAccuracy b t ∧
      tripleCost focal t ≤ 60 * μ.avg focal ∧ tripleCost full t ≤ 60 * μ.avg full := by
  have ha (t : T × T × T) : majorityAccuracy b t ≤ 1 := by
    refine (mean_mono (g := fun _ : X => 1) ?_).trans (mean_const _).le
    intro x
    split <;> norm_num
  obtain ⟨t,ht,ha',hq',hw'⟩ := μ.triple.choose_tape (focal := tripleCost focal)
    (full := tripleCost full) ha (fun _ => add_nonneg (add_nonneg (hq _) (hq _)) (hq _))
      (fun _ => add_nonneg (add_nonneg (hw _) (hw _)) (hw _)) (μ.majority_mean h)
  have he (g : T → ℝ) : μ.triple.avg (tripleCost g) = 3 * μ.avg g := μ.triple_cost g
  rw [he] at hq' hw'
  exact ⟨t,ht,by linarith only [ha'],by linarith only [hq'],by linarith only [hw']⟩

end Law
end RangeParity
