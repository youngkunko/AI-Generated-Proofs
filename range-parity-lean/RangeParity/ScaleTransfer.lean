import RangeParity.Randomized
import RangeParity.Horizon

/-!
# Final-query lower bound on an n by n grid

One choice of the public distribution works for all machines satisfying
the width and update budgets. The minimum depth absorbs the additive
cost of discarding histories.
-/
namespace RangeParity.Online
open WindowCost

/-- Choose the horizon after the depth. Enlarging the horizon preserves
every window and makes the operation count comparable to the grid side. -/
theorem large_horizon {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W (2^36) ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 2^36 ≤ p.D ∧ 32*(p.L+1)*p.N+1 ≤ n ∧
      n ≤ 130*p.L*p.N ∧ 2*p.N*(4*p.L+p.L) ≤ n ∧
      (Real.log n / (1300*Real.log W))^(5/3:ℝ) ≤ (p.D:ℝ)^(5/3:ℝ) := by
  have hw : 2 ≤ W := (le_self_pow₀ (by decide : 1 ≤ (2:ℕ))
    (by decide : 16384 ≠ (0:ℕ))).trans large
  have hk : 1 ≤ (2:ℕ)^36 := by decide
  obtain ⟨D,hd,hs,_,hf,hlog⟩ := choose_depth hw hk budget width
  have hL : 0 < 2*D := Nat.mul_pos (by decide) (hk.trans hd)
  have hH : 0 < steps (W^128) D := steps_pos (pow_pos (by omega) _) _
  obtain ⟨hmin,hmax,hfill,hops⟩ := horizon_bounds hL hH hs
  let p : Params := {
    W := W
    D := D
    large := large
    even := even
    wide := hw
    deep := (by decide : K ≤ 2^36).trans hd
    fits := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hf
    N := (n-1) / (32 * (2*D+1))
    horizon := hmin }
  exact ⟨p,rfl,hd,hmax,hfill,hops,horizon_scale ((side_pos W _).trans_le budget) hw hlog⟩

/-- The scale is already at least twice the fixed additive term. -/
theorem absorb {D : ℕ} {x : ℝ} (hd : 2^36 ≤ D)
    (h : (D:ℝ)^(5/3:ℝ) ≤ 600*(200*(K:ℝ)*(x+15))) :
    (D:ℝ)^(5/3:ℝ) ≤ 240000*(K:ℝ)*x := by
  have hmin : 240000*(K:ℝ)*15 ≤ (D:ℝ)^(5/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D)]
    have hs : ((2:ℝ)^36)^5 ≤ (D:ℝ)^5 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
    norm_num [K] at hs ⊢
    exact le_trans (by norm_num) hs
  linarith only [h,hmin]

/-- Distributional version. Both accuracy and work are averaged over
the input and the private machine tape, with no per-tape cost bound. -/
theorem final_query_avg {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W (2^36) ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 2^36 ≤ p.D ∧ 32*(p.L+1)*p.N+1 ≤ n ∧
      n ≤ 130*p.L*p.N ∧ 2*p.N*(4*p.L+p.L) ≤ n ∧
      ∀ (A V : ℕ) (T : Type) [Fintype T] (μ : Law T) (M : T → p.Algorithm A V)
        (tu : ℝ), A*V+1 ≤ 2^W → 8*tu ≤ W →
        (2:ℝ)/3 ≤ μ.avg (fun t => p.accuracy (fun _ : Unit => M t) (fun _ _ => none)) →
        μ.avg (fun t => p.totalCost (fun _ : Unit => M t) (fun _ _ => none)) ≤
          2 * (p.N:ℝ) * 4 * p.L * tu →
        (Real.log n / (1300 * Real.log W))^(5/3:ℝ) ≤ 240000 * (K:ℝ) *
          μ.avg (fun t => p.queryCost (fun _ : Unit => M t) (fun _ _ => none)) := by
  obtain ⟨p,hw,hd,hfit,hfill,hops,hscale⟩ := large_horizon large even budget width
  refine ⟨p,hw,hd,hfit,hfill,hops,?_⟩
  intro A V T inst μ M tu pair ht ha hu
  rw [← hw] at pair ht
  exact hscale.trans (absorb hd (p.randomized_final_query μ M pair ht ha hu))

/-- For every choice of table, stopping time and query the probability of
a correct answer is at least two thirds. The cost requirement concerns
the uninterrupted insertion stream. The same distribution works for all
address and value alphabets satisfying the pair bound. -/
theorem final_query {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W (2^36) ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 2^36 ≤ p.D ∧ 32*(p.L+1)*p.N+1 ≤ n ∧
      n ≤ 130*p.L*p.N ∧ 2*p.N*(4*p.L+p.L) ≤ n ∧
      ∀ (A V : ℕ) (T : Type) [Fintype T] (μ : Law T) (M : T → p.Algorithm A V)
        (tu : ℝ), A*V+1 ≤ 2^W → 8*tu ≤ W →
        (∀ (X : p.Table) (b : p.Mark) (j : p.Ask),
          (2:ℝ)/3 ≤ μ.avg (fun t => if (M t).answer (p.stream (fun _ _ => none) ((),X))
            (p.focal b) (p.raw j) = p.truth X b j then 1 else 0)) →
        (∀ X : p.Table, μ.avg (fun t =>
          (((M t).start (p.stream (fun _ _ => none) ((),X)) (2*p.N)).cost:ℝ)) ≤
            2 * (p.N:ℝ) * 4 * p.L * tu) →
        (Real.log n / (1300 * Real.log W))^(5/3:ℝ) ≤ 240000 * (K:ℝ) *
          μ.avg (fun t => p.queryCost (fun _ : Unit => M t) (fun _ _ => none)) := by
  obtain ⟨p,hw,hd,hfit,hfill,hops,hscale⟩ := large_horizon large even budget width
  refine ⟨p,hw,hd,hfit,hfill,hops,?_⟩
  intro A V T inst μ M tu pair ht ha hu
  rw [← hw] at pair ht
  exact hscale.trans (absorb hd (p.randomized_final_query_of_pointwise μ M pair ht ha hu))

end RangeParity.Online
