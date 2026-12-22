import RangeParity.TapeQuery
import RangeParity.Integrate
import RangeParity.LegalStream

/-!
# The two bounds for any probability space of private tapes

A tape selects one total adaptive machine independently of the inputs.
Only real-valued success and work statistics need to be integrable.
The same distribution parameters work for both experiments.
-/
noncomputable section
namespace RangeParity.Online
open MeasureTheory WindowCost Params

theorem arbitrary_tapes {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W (2^36) ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 2^36 ≤ p.D ∧ 32*(p.L+1)*p.N+1 ≤ n ∧
      p.LegalStream n ∧ p.operations ≤ n ∧ n ≤ 13*p.operations ∧
      ∀ (A V : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T)
        [IsProbabilityMeasure μ] (F : T → p.Algorithm A V), A*V+1 ≤ 2^W →
        (∀ tu : ℝ, 8*tu ≤ W →
          Integrable (fun t => p.hit (F t)) μ →
          Integrable (fun t => p.Q (F t)) μ → Integrable (fun t => p.U (F t)) μ →
          (2:ℝ)/3 ≤ (∫ t, p.hit (F t) ∂μ) →
          (∫ t, p.U (F t) ∂μ) ≤ 2 * (p.N:ℝ) * 4 * p.L * tu →
          (Real.log n / (1300*Real.log W))^(5/3:ℝ) ≤
            240000 * (K:ℝ) * (∫ t, p.Q (F t) ∂μ)) ∧
        (Integrable (fun t => MQ.accuracy p (F t)) μ →
          Integrable (fun t => MQ.total p (F t)) μ →
          (2:ℝ)/3 ≤ (∫ t, MQ.accuracy p (F t) ∂μ) →
          (n:ℝ)*(Real.log n/(1300*Real.log W))^(5/3:ℝ) ≤
            405600000 * (K:ℝ) * (∫ t, MQ.total p (F t) ∂μ)) := by
  obtain ⟨p,hw,hd,hfit,hfill,hops,hscale⟩ := large_horizon large even budget width
  obtain ⟨hp1,hp2⟩ := p.operation_count hfill hops
  refine ⟨p,hw,hd,hfit,p.legalStream hfit,hp1,hp2,?_⟩
  intro A V T m μ prob F pair
  rw [← hw] at pair
  constructor
  · intro tu ht ia iq iu ha hu
    rw [← hw] at ht
    have h := integrate_bound μ (L := (p.D:ℝ)^(5/3:ℝ)) (a := 200 * (K:ℝ))
      (b := 200 * (K:ℝ) * (12 / ((p.N:ℝ)*p.W)) / p.W) (c := 200 * (K:ℝ) * 3 / p.W)
      (by positivity) ia iq iu (fun t => p.hit_le (F t))
      (by
        intro t
        obtain ⟨hq,hu'⟩ := p.costs_nonneg (F t)
        positivity) ha (fun t => p.query_tape (F t) pair)
    exact hscale.trans (absorb hd (h.trans
      (mul_le_mul_of_nonneg_left (p.query_budget ht hu) (by norm_num))))
  · intro ia iw ha
    have h := integrate_bound μ (L := (p.D:ℝ)^(5/3:ℝ))
      (a := 200 * (K:ℝ) * 13 / ((p.N:ℝ)*p.L)) (b := 0) (c := 200 * (K:ℝ) * 15)
      (by positivity) ia iw iw (fun t => MQ.accuracy_le_one p (F t))
      (by
        intro t
        have := MQ.work_nonneg p (F t)
        positivity) ha (by
        intro t hh
        refine (MQ.tape_bound p (F t) pair hh).trans_eq ?_
        ring)
    let u := ∫ t, MQ.total p (F t) ∂μ
    have hr : (p.D:ℝ)^(5/3:ℝ) ≤
        600 * (200 * (K:ℝ) * (13 * (u / ((p.N:ℝ)*p.L)) + 15)) := by
      refine h.trans_eq ?_
      unfold u
      ring
    have h' := hscale.trans (absorb hd hr)
    have hn : (n:ℝ) ≤ 130*(p.L:ℝ)*p.N := by exact_mod_cast hfill
    have hn' := p.npos
    have hl := MQ.lp p
    refine (mul_le_mul hn h' (by positivity) (by positivity)).trans_eq ?_
    unfold u
    field_simp
    ring

end RangeParity.Online
