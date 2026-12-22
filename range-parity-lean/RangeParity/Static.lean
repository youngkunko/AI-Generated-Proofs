import RangeParity.Envelope
import RangeParity.Moment
import RangeParity.Separation

/-!
# One fixed public tape and selector

There are q+1 batches and e independent hidden bits. Each batch selects n
visits. V counts all chronological visits in the full r-tuple. The map site
connects selected visits in the Fourier expansion to the full exposure.
The counting hypothesis applies to the original space before any load test.
-/
noncomputable section
namespace RangeParity
open Finset

structure Exposure (k D R : ℕ) where
  W : ℕ
  large : 2^16384 ≤ W
  wide : 4 ≤ W
  r : ℕ
  positive : 0 < r
  even : Even r
  g : ℕ
  scale : D ≤ R * g
  V : ℕ
  size : 8192 * (k * g * r) ≤ V
  e : ℕ
  q : ℕ
  n : ℕ
  m : ℕ
  advice : m ≤ 2^V
  edge : Fin (q+1) → Fin n → Fin e
  code : (Fin e → Bool) → Fin m
  decoder : Fin m → Fin (q+1) → ℝ
  bounded : ∀ msg y, |decoder msg y| ≤ 1
  regular : Fin (q+1) → Prop
  support : ∀ msg y, decoder msg y ≠ 0 → regular y
  full : (Fin r → Fin (q+1)) → Fin V → Fin e
  site : (Fin r × Fin n) ↪ Fin V
  consistent : ∀ ys j, full ys (site j) = Moment.visits edge ys j
  selected : V ≤ 1024 * (univ.image site).card
  marks : (Fin r → Fin (q+1)) → Finset (Fin V)
  light : ∀ ys, (∀ j, regular (ys j)) → 8192 * (marks ys).card ≤ V
  a : ℕ
  b : ℕ
  denom : 0 < b
  rare : a * W ≤ b
  branch : Repeats.BranchBound univ univ
    (fun ys => Repeats.repeats univ (marks ys) (full ys)) a b

namespace Exposure
variable {k D R : ℕ} (z : Exposure k D R)

def rep (ys : Fin z.r → Fin (z.q+1)) :=
  Repeats.repeats univ (z.marks ys) (z.full ys)

def c := Moment.mean fun x => |Moment.corr z.edge (z.decoder (z.code x)) x|

theorem nonneg : 0 ≤ z.c := by
  unfold c Moment.mean
  positivity

theorem private_visit (ys : Fin z.r → Fin (z.q+1))
    (hr : ∀ j, z.regular (ys j)) (hf : ¬ Repeats.cutoff z.V ≤ (z.rep ys).card) :
    ∃ i, ∀ j, Moment.visits z.edge ys j = Moment.visits z.edge ys i → j = i := by
  have hn : (univ : Finset (Fin z.V)).card = z.V := by simp
  have hrep : 4096 * (z.rep ys).card < z.V := by
    unfold Repeats.cutoff at hf
    omega
  obtain ⟨a, ha, hp⟩ := Repeats.private_of_regular univ (univ.image z.site)
    (z.marks ys) (z.full ys) (subset_univ _) (hn.le.trans z.selected)
    ((z.light ys hr).trans hn.ge) (hrep.trans_eq hn.symm)
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  refine ⟨i, fun j he => z.site.injective (hp _ (mem_univ _) ?_)⟩
  rw [z.consistent, z.consistent, he]

def prob := Moment.mean fun ys =>
  if Repeats.cutoff z.V ≤ (z.rep ys).card then (1:ℝ) else 0

theorem moment : z.c ^ z.r ≤ (z.m:ℝ) * z.prob := by
  have h := Moment.butterfly_advice z.even z.edge z.decoder z.code z.regular
    (fun ys => Repeats.cutoff z.V ≤ (z.rep ys).card) z.bounded z.support z.private_visit
  rw [Fintype.card_fin] at h
  exact h

theorem envelope : (z.m:ℝ) * z.prob * (z.W:ℝ)^(k*z.g*z.r) ≤ 1 := by
  have h := Envelope.bound z.rep z.branch z.advice z.denom z.rare z.large z.size
  unfold prob Moment.mean
  simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using h

theorem small {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    z.c * (z.W:ℝ)^(k*(C*v^3+1)) < 1 := by
  have hW : (1:ℝ) < z.W := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < (4:ℕ)) z.wide)
  by_contra! hs
  exact Separation.incompatible hW hk z.positive z.nonneg hs z.moment z.envelope
    (Separation.gap hR hv budget z.scale)

end Exposure
end RangeParity
