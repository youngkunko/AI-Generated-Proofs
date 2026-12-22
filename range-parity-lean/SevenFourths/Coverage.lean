import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Coverage by one of `s` disjoint gaps

A true path visits a finite set of positives. Each positive `u` has an
overlap exponent `b u` (in the paper `b(q,u)`, the smallest per-element
exponent of a forcing witness among earlier requirements). The marks, and
so the values `b u`, are common to all rates.

Rate number `r ∈ [1,s]` uses the exponent `z = 100 r`. A visit is *strong*
at `z` if `b ≤ z - 50`, *in the gap* if `z - 50 < b ≤ z + 50`, and *smooth*
otherwise. The gaps of different rates are disjoint, so some rate has at
most `⌊n / s⌋` gap positives on a path with `n` positives. A positive that
is not certified at the final exponent, `b > 100 s + 50`, is smooth at
every rate. An infinite exponent can be represented by any real number
above `100 s + 50`.
-/

noncomputable section
namespace RangeParity.SevenFourths
open Finset

def InGap (r : ℕ) (b : ℝ) : Prop := 100 * (r:ℝ) - 50 < b ∧ b ≤ 100 * (r:ℝ) + 50

instance (r : ℕ) (b : ℝ) : Decidable (InGap r b) := by unfold InGap; infer_instance

theorem gap_unique {r r' : ℕ} {b : ℝ} (h : InGap r b) (h' : InGap r' b) : r = r' := by
  unfold InGap at h h'
  have h1 : (r:ℝ) < r' + 1 := by linarith
  have h2 : (r':ℝ) < r + 1 := by linarith
  have : r < r' + 1 := by exact_mod_cast h1
  have : r' < r + 1 := by exact_mod_cast h2
  omega

/-- The gap positives of the path at rate `r`. -/
def gaps {ι : Type*} (P : Finset ι) (b : ι → ℝ) (r : ℕ) : Finset ι :=
  P.filter fun u => InGap r (b u)

/-- Disjointness of the gaps bounds the total count over all rates. -/
theorem sum_gaps {ι : Type*} (P : Finset ι) (b : ι → ℝ) (s : ℕ) :
    ∑ r ∈ Icc 1 s, (gaps P b r).card ≤ P.card := by
  classical
  have hd : ((Icc 1 s : Finset ℕ) : Set ℕ).PairwiseDisjoint (gaps P b) := by
    intro r _ r' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hne (gap_unique (mem_filter.mp hu).2 (mem_filter.mp hu').2)
  rw [← card_biUnion hd]
  apply card_le_card
  intro u hu
  obtain ⟨r, _, hr⟩ := mem_biUnion.mp hu
  exact (mem_filter.mp hr).1

/-- **Coverage.** Some rate has at most `⌊n/s⌋` gap positives. -/
theorem good_rate {ι : Type*} (P : Finset ι) (b : ι → ℝ) {s : ℕ} (hs : 0 < s) :
    ∃ r ∈ Icc 1 s, (gaps P b r).card ≤ P.card / s := by
  by_contra! h
  have hlt : ∑ _r ∈ Icc 1 s, (P.card / s + 1) ≤ ∑ r ∈ Icc 1 s, (gaps P b r).card :=
    sum_le_sum fun r hr => h r hr
  rw [sum_const, Nat.card_Icc, smul_eq_mul] at hlt
  have hle := (hlt.trans (sum_gaps P b s))
  have hm := Nat.lt_div_mul_add (a := P.card) hs
  have he : (s + 1 - 1) * (P.card / s + 1) = P.card / s * s + s := by
    rw [Nat.add_sub_cancel]; ring
  rw [he] at hle
  exact absurd hle (not_le.mpr hm)

/-- A positive failing the final certificate is smooth at every rate. -/
theorem smooth_of_uncovered {s r : ℕ} (hr : r ∈ Icc 1 s) {b : ℝ}
    (hb : 100 * (s:ℝ) + 50 < b) : 100 * (r:ℝ) + 50 < b := by
  have : (r:ℝ) ≤ s := by exact_mod_cast (mem_Icc.mp hr).2
  linarith

/-- Every visit is strong, in the gap, or smooth, at every rate. -/
theorem trichotomy (r : ℕ) (b : ℝ) :
    b ≤ 100 * (r:ℝ) - 50 ∨ InGap r b ∨ 100 * (r:ℝ) + 50 < b := by
  unfold InGap
  by_cases h1 : b ≤ 100 * (r:ℝ) - 50
  · exact Or.inl h1
  · by_cases h2 : b ≤ 100 * (r:ℝ) + 50
    · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
    · exact Or.inr (Or.inr (lt_of_not_ge h2))

/-- With `h = v³` requirements and `s = v` rates the gap budget is `v²`. -/
theorem gap_budget {ι : Type*} (P : Finset ι) (b : ι → ℝ) {v : ℕ} (hv : 0 < v)
    (hP : P.card ≤ v^3) : ∃ r ∈ Icc 1 v, (gaps P b r).card ≤ v^2 := by
  obtain ⟨r, hr, hc⟩ := good_rate P b hv
  refine ⟨r, hr, hc.trans ?_⟩
  apply (Nat.div_le_div_right hP).trans
  rw [show v^3 = v^2 * v by ring, Nat.mul_div_cancel _ hv]

end RangeParity.SevenFourths
