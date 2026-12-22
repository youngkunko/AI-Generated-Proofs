import RangeParity.Static

/-!
# Interaction before the query is revealed

Fix the public coins and Bob's side information when applying the moment.
Alice sends bits. Bob's next message may have any alphabet, represented by
the continuation he selects from his input and the current transcript.
A leaf describes Bob's view, which can include every earlier message.
Only the decoder receives the query. There is no uniform round bound.
-/
noncomputable section
namespace RangeParity
namespace Prequery

inductive Protocol (X B M : Type) where
  | done (view : M)
  | alice (bit : X → Bool) (zero one : Protocol X B M)
  | bob (next : B → Protocol X B M)

namespace Protocol
variable {X B M : Type}

def play : Protocol X B M → X → B → M
  | .done m, _, _ => m
  | .alice f l r, x, b => if f x then r.play x b else l.play x b
  | .bob next, x, b => (next b).play x b

/-- This budget charges only bits sent by Alice. -/
def budget : Protocol X B M → ℕ → Prop
  | .done _, _ => True
  | .alice _ l r, n => 0 < n ∧ l.budget (n-1) ∧ r.budget (n-1)
  | .bob next, n => ∀ b, (next b).budget n

variable [DecidableEq M]
def views : Protocol X B M → B → Finset M
  | .done m, _ => {m}
  | .alice _ l r, b => l.views b ∪ r.views b
  | .bob next, b => (next b).views b

theorem mem_views (p : Protocol X B M) (x : X) (b : B) : p.play x b ∈ p.views b := by
  induction p with
  | done m => simp [play, views]
  | alice f l r hl hr => cases h : f x <;> simp [play, views, h, hl, hr]
  | bob next ih => exact ih b

theorem views_bound (p : Protocol X B M) (b : B) {n : ℕ} (h : p.budget n) :
    (p.views b).card ≤ 2^n := by
  induction p generalizing n with
  | done m =>
    simp only [views, Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | alice f l r hl hr =>
    simp only [budget] at h
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) h.1)
    | succ n =>
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (hl h.2.1) (hr h.2.2)).trans ?_)
      simp [pow_succ, Nat.mul_two]
  | bob next ih => exact ih b (h b)

end Protocol
end Prequery

namespace Exposure
open Moment Prequery

/-- Apply the same moment bound to arbitrary pre-reveal interaction.
For each fixed b the uniform hidden labels must remain uniform. Bob
may adapt freely to the query after the transcript has been fixed. -/
theorem interactive_small {k D R C v : ℕ} (z : Exposure k D R)
    (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D)
    {B M : Type} (p : Protocol (Fin z.e → Bool) B M) (b : B)
    (communication : p.budget z.V) (decode : M → Fin (z.q+1) → ℝ)
    (bounded : ∀ m q, |decode m q| ≤ 1)
    (support : ∀ m q, decode m q ≠ 0 → z.regular q) :
    mean (fun x => |corr z.edge (decode (p.play x b)) x|) *
      (z.W:ℝ)^(k*(C*v^3+1)) < 1 := by
  classical
  let S := p.views b
  let e := Fintype.equivFin (↥S)
  let a : (Fin z.e → Bool) → ↥S := fun x => ⟨p.play x b, p.mem_views x b⟩
  have hm : Fintype.card (↥S) ≤ 2^z.V := by
    rw [Fintype.card_coe]
    exact p.views_bound b communication
  let y : Exposure k D R := { z with
    m := Fintype.card (↥S)
    advice := hm
    code := fun x => e (a x)
    decoder := fun i => decode (e.symm i).val
    bounded := fun i => bounded (e.symm i).val
    support := fun i => support (e.symm i).val }
  have hx : y.c = mean (fun x => |corr z.edge (decode (p.play x b)) x|) := by
    change mean (fun x => |corr z.edge (decode (e.symm (e (a x))).val) x|) = _
    simp only [Equiv.symm_apply_apply, a]
  rw [← hx]
  exact y.small hk hR hv budget

end Exposure
end RangeParity
