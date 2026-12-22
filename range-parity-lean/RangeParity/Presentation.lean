import RangeParity.Static
import RangeParity.Batching

/-!
# Removing the public coins

A finite public-coin simulation can be checked one batch and one row at a
time. Its random tape and row are reindexed as public data and uniform hidden
bits. No conditioning on good executions is permitted in this reindexing.
-/
noncomputable section
namespace RangeParity
open Finset Moment

namespace Moment
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mean_equiv (e : X ≃ Y) (f : Y → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean, mean, Fintype.card_congr e, Equiv.sum_comp]

theorem mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [mean, ← mul_assoc, h]

theorem mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, mul_add]

theorem mean_le_const [Nonempty X] {c : ℝ} {f : X → ℝ} (h : ∀ x, f x ≤ c) :
    mean f ≤ c := (mean_mono h).trans_eq (mean_const _)

end Moment

namespace Exposure
variable {k D R : ℕ} (z : Exposure k D R)

/-- Signed normalized decoder, multiplied by the true XOR sign. -/
def signed (A : ℕ) (x : Fin z.e → Bool) (y : Fin (z.q+1)) :=
  (z.W:ℝ)^(k*A) * (z.decoder (z.code x) y * chi (z.edge y) x)

theorem signed_bound {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    mean (fun x => mean (z.signed (C*v^3) x)) ≤ (58/100:ℝ)^k/2 := by
  have hW : (4:ℝ) ≤ z.W := by exact_mod_cast z.wide
  have hw : 0 < (z.W:ℝ) := by linarith
  have hc : mean (fun x => mean (z.signed (C*v^3) x)) ≤ (z.W:ℝ)^(k*(C*v^3))*z.c := by
    unfold signed
    simp only [mean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mean_mono (fun _ => le_abs_self _)
  apply hc.trans
  apply le_of_mul_le_mul_right _ (pow_pos hw k)
  calc
    _ = z.c * (z.W:ℝ)^(k*(C*v^3+1)) := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
    _ ≤ 1 := (z.small hk hR hv budget).le
    _ ≤ (58/100:ℝ)^k / 2 * (z.W:ℝ)^k := by
      have h : (2:ℝ) ≤ (58 / 100 * z.W : ℝ)^k :=
        (show (2:ℝ) ≤ 58 / 100 * (z.W:ℝ) by linarith).trans
          (le_self_pow₀ (by linarith : (1:ℝ) ≤ 58/100 * (z.W:ℝ)) hk.ne')
      rw [mul_pow] at h
      linarith

end Exposure

/-- A uniform tape Z is sampled independently of the row X and query Q.
For a fixed public input the function code is chosen before the batch is
seen. The frame and both equivalences may depend on that public input. -/
structure Presentation (X Q : Type) (k D R : ℕ) where
  tapes : ℕ
  publicSize : ℕ
  bits : ℕ
  split : (X × Fin (tapes+1)) ≃ (Fin (publicSize+1) × (Fin bits → Bool))
  frame : Fin (publicSize+1) → Exposure k D R
  labels : ∀ a, (Fin bits → Bool) ≃ (Fin (frame a).e → Bool)
  queries : ∀ a, Q ≃ Fin ((frame a).q + 1)

namespace Presentation
variable {X Q : Type} [Fintype X] [Fintype Q] {k D R : ℕ} (z : Presentation X Q k D R)

def output (A : ℕ) (u : Fin (z.publicSize+1) × (Fin z.bits → Bool)) (q : Q) :=
  (z.frame u.1).signed A (z.labels u.1 u.2) (z.queries u.1 q)

def estimate (A : ℕ) (x : X) (q : Q) :=
  mean (fun t => z.output A (z.split (x,t)) q)

theorem upper {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    mean (fun x => mean (z.estimate (C*v^3) x)) ≤ (58/100:ℝ)^k/2 := by
  have hs : ∀ x, mean (z.estimate (C*v^3) x) =
      mean (fun t => mean (z.output (C*v^3) (z.split (x,t)))) := by
    intro x
    exact mean_comm (fun q t => z.output (C*v^3) (z.split (x,t)) q)
  simp_rw [hs]
  have he := mean_equiv z.split (fun u => mean (z.output (C*v^3) u))
  rw [Batching.joint_mean, Batching.joint_mean (fun u => mean (z.output (C*v^3) u))] at he
  rw [he]
  apply mean_le_const
  intro a
  have hq : ∀ x, mean (z.output (C*v^3) (a,x)) =
      mean ((z.frame a).signed (C*v^3) (z.labels a x)) :=
    fun x => mean_equiv (z.queries a) _
  simp_rw [hq]
  exact (mean_equiv (z.labels a) (fun x => mean ((z.frame a).signed (C*v^3) x))).le.trans
    ((z.frame a).signed_bound hk hR hv budget)

theorem compare [Nonempty X] [Nonempty Q] {C v : ℕ}
    (hk : 0 < k) (hR : 0 < R) (hv : 0 < v) (budget : 4*R*(C+1)*v^3 ≤ D)
    (f : X → Q → ℝ) (h : ∀ x q, |z.estimate (C*v^3) x q - f x q| ≤ (58/100:ℝ)^k/8) :
    mean (fun x => mean (f x)) ≤ 5*(58/100:ℝ)^k/8 := by
  let ε := (58/100:ℝ)^k/8
  have hn : ∀ x, mean (f x) ≤ mean (z.estimate (C*v^3) x) + ε := by
    intro x
    rw [← mean_const (X := Q) ε, ← mean_add]
    apply mean_mono
    intro q
    exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x q)).2)
  have hl := mean_mono hn
  rw [mean_add, mean_const] at hl
  unfold ε at hl
  linarith only [hl, z.upper hk hR hv budget]

end Presentation
end RangeParity
