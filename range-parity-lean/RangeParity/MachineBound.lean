import RangeParity.Inputs
import RangeParity.RoundAccounting

/-! # Constructing all epoch views for an arbitrary machine -/
noncomputable section
namespace RangeParity.Online.Params
open Finset Geometry Moment WindowCost Execution

variable (p : Params) {σ : Type} [Fintype σ] [Nonempty σ] {A V : ℕ}
  (M : σ → p.Algorithm A V) (past : σ → ℕ → Option Point)

def state (x : p.Hist σ) := (M x.1.1).focal (p.stream past x.1) (p.focal x.2)
def used (s : p.Source σ) (j : ℕ) := ((M s.1).start (p.stream past s) j).cost
def spent (i : ℕ) (x : p.Hist σ) :=
  p.used M past x.1 (p.last i x.2) - p.used M past x.1 (p.first i x.2)
def afterWork (i : ℕ) (x : p.Hist σ) :=
  p.used M past x.1 (stop x.2) - p.used M past x.1 (p.last i x.2)

def totalCost := mean (fun s : p.Source σ => (p.used M past s (2*p.N):ℝ))
def normalized := 2 * p.totalCost M past / ((p.N:ℝ) * p.W)
def answer (x : p.Hist σ) (j : p.Ask) :=
  (M x.1.1).answer (p.stream past x.1) (p.focal x.2) (p.raw j)
def cost (x : p.Hist σ) (j : p.Ask) :=
  (M x.1.1).queryCost (p.stream past x.1) (p.focal x.2) (p.raw j)
def success (x : p.Hist σ) (j : p.Ask) := decide (p.answer M past x j = p.truth x.1.2 x.2 j)
def accuracy := mean (fun y : p.Hist σ × p.Ask => if p.success M past y.1 y.2 then (1:ℝ) else 0)
def queryCost := mean (fun y : p.Hist σ × p.Ask => (p.cost M past y.1 y.2 : ℝ))

theorem avg_right {T : Type} [Fintype T] (f : T → ℝ) (b : ℝ) :
    mean (fun x => f x * b) = mean f * b := by simp only [mean, ← sum_mul, mul_assoc]

omit [Nonempty σ] in
theorem factor (i : ℕ) :
    (count p.W i:ℝ) * p.W * p.normalized M past =
      mean (fun s : p.Source σ =>
        2 * (size p.B i:ℝ) * (p.used M past s (2*p.N):ℝ) / p.N) := by
  simp only [div_eq_mul_inv, avg_right, mean_mul]
  have hw : (p.W:ℝ) ≠ 0 := by exact_mod_cast (show p.W ≠ 0 by have := p.wide; omega)
  change (size p.B i:ℝ) * p.W * (2 * p.totalCost M past / ((p.N:ℝ)*p.W)) =
    2 * (size p.B i:ℝ) * p.totalCost M past * (p.N:ℝ)⁻¹
  rw [div_eq_mul_inv, mul_inv_rev]
  field_simp

omit [Nonempty σ] in
theorem spent_bound (i : ℕ) :
    mean (fun x => (p.spent M past i x:ℝ)) ≤ (count p.W i:ℝ) * p.W * p.normalized M past := by
  rw [p.factor, Batching.joint_mean]
  apply mean_mono
  intro s
  refine ((M s.1).mean_window (p.stream past s) p.N p.B i).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) (size p.B i)]

omit [Nonempty σ] in
theorem after_bound (i : ℕ) :
    mean (fun x => (p.afterWork M past i x:ℝ)) * (p.W:ℝ)^128 ≤
      (count p.W i:ℝ) * p.W * p.normalized M past := by
  rw [p.factor, Batching.joint_mean, ← avg_right, ← Nat.cast_pow]
  exact mean_mono (fun s => (M s.1).mean_later (p.stream past s) p.N p.bwide i)

variable (pair : A*V+1 ≤ 2^p.W)
def arena (pair : A*V+1 ≤ 2^p.W) : Arena (p.Hist σ) (epochs p.D) p.W p.L p.q A V where
  large := p.large
  even := p.even
  wide := p.wide
  card := by rw [epochs_card]; have := p.fits; omega
  sizes := by
    intro i hi
    rw [epochs_card]
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have := p.dpos
    have := p.fits
    unfold L
    omega
  pair := pair
  coords := p.coords
  schedule := p.publicSchedule
  ds x := p.deposits x.1.2 x.2
  ok x := p.matchesPrefix _ _
  memory x := (p.state M past x).mem
  registers x := (p.state M past x).reg
  tree x j := (M x.1.1).compressedQuery (p.stream past x.1) (p.focal x.2) (p.raw j)
  ro x j := (M x.1.1).readOnly _ _ _
  probes := p.cost M past
  success := p.success M past
  returns := by
    intro x j hs ht
    exact ((M x.1.1).compressed_answer (p.stream past x.1) (p.focal x.2) (p.raw j) ht).trans
      (congrArg some (of_decide_eq_true hs))
  length x j := (M x.1.1).compressed_length _ _ _ _
  owner x a := ((p.state M past x).last a).bind (p.writer x.2)
  window := p.spent M past
  later := p.afterWork M past
  a := p.normalized M past
  a0 := by unfold normalized totalCost mean; positivity
  window_mean i _ := p.spent_bound M past i
  later_mean i _ := p.after_bound M past i

theorem ends {i : ℕ} (hi : i ∈ epochs p.D) (t : p.Mark) :
    p.last i t ≤ p.focal t + 1 := by rw [p.focal_succ]; exact (p.bounds hi t).2.2

def cut {i : ℕ} (hi : i ∈ epochs p.D) :
    (p.arena M past pair).Cut i (p.Public σ i) where
  hi := hi
  split := p.split hi
  outside := p.rest hi
  perm := p.perm hi
  algorithm y r j := (M y.1.1).algorithm (p.focal y.2) r (p.ask j)
  code _ := rfl
  before y := ((M y.1.1).start (p.stream past (p.zeroed hi y)) (p.first i y.2)).mem
  fallback x := (M x.1.1).fallback (p.stream past x.1)
    (p.first i x.2) (p.last i x.2) (p.focal x.2)
  owns := by
    intro x a h
    obtain ⟨j, he, hlo, hhi⟩ := (M x.1.1).changed_last (p.stream past x.1)
      (p.bounds hi x.2).1 (p.ends hi x.2) h
    change (((M x.1.1).focal (p.stream past x.1) (p.focal x.2)).last a).bind (p.writer x.2) = _
    rw [he, Option.bind_some]
    exact p.writer_eq hi (mem_Ico.mpr ⟨hlo,hhi⟩)
  touched x := (M x.1.1).changes_card (p.stream past x.1) (p.bounds hi x.2).1 (p.ends hi x.2)
  tail := by
    intro x
    change (univ.filter fun a =>
      (M x.1.1).fallback (p.stream past x.1) (p.first i x.2) (p.last i x.2) (p.focal x.2) a ≠
      ((M x.1.1).start (p.stream past (p.zeroed hi (p.split hi x).1)) (p.first i x.2)).mem a).card
        ≤ p.afterWork M past i x
    rw [p.before M past hi x]
    have h := (M x.1.1).later_card (p.stream past x.1) (p.bounds hi x.2).1 (p.ends hi x.2)
    rw [p.focal_succ] at h
    exact h

/-- Every window is generated by the one actual machine execution. -/
theorem windows (ha : (133:ℝ)/200 ≤ p.accuracy M past) :
    ∀ i ∈ epochs p.D, Nonempty (((p.arena M past pair).model ha).Window i) :=
  fun _ hi => ⟨(p.cut M past pair hi).view ha⟩

theorem certificates (ha : (133:ℝ)/200 ≤ p.accuracy M past) :
    ((p.arena M past pair).model ha).run.HasCertificates 16384 4096 :=
  ((p.arena M past pair).model ha).certificates (p.windows M past pair ha)

include pair
/-- A public mixture of arbitrary machines. The only behavioral
premise is their average probability of giving the true answer. -/
theorem tradeoff (ha : (133:ℝ)/200 ≤ p.accuracy M past) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 200 * (K:ℝ) * (p.queryCost M past +
      3 * (2*p.normalized M past + 1) / p.W) := by
  have h := (p.arena M past pair).lower ha (by rw [epochs_card]; exact p.deep)
    (fun i hi => ⟨p.Public σ i, inferInstance, inferInstance, ⟨p.cut M past pair hi⟩⟩)
  rw [epochs_card, ← add_assoc, ← two_mul] at h
  exact h

/-- Final-query distribution. There are no intervening queries in this stream.
The update budget is an expectation over all 2N complete rounds. -/
theorem final_query (ha : (133:ℝ)/200 ≤ p.accuracy M (fun _ _ => none))
    (hu : p.totalCost M (fun _ _ => none) ≤ (p.N:ℝ) * p.W * p.W) :
    (p.D:ℝ)^(5/3:ℝ) ≤ 200 * (K:ℝ) * (p.queryCost M (fun _ _ => none) + 15) := by
  have hw : (1:ℝ) ≤ p.W := by exact_mod_cast le_trans (by decide : 1 ≤ 2) p.wide
  have hw0 : (0:ℝ) < p.W := by linarith
  have h : p.normalized M (fun _ _ => none) ≤ 2 * p.W := by
    have := p.npos
    unfold normalized
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hu]
  apply (p.tradeoff M _ pair ha).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  exact (div_le_iff₀ hw0).mpr (by linarith)

end RangeParity.Online.Params
