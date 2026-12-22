import RangeParity.Interleaved
import RangeParity.ScaleTransfer

noncomputable section

namespace RangeParity.Online
open Geometry WindowCost Params Params.MQ

namespace Params
variable (p : Params)

def operations := 2*p.N*(4*p.L+p.L)

/-- Legality for the entire update stream, including the prefix at each mark. -/
theorem legal {n : ℕ} (hn : 32*(p.L+1)*p.N+1 ≤ n)
    (X : p.Table) (j : p.Ask) :
    let s := MQ.plain p X
    let ps := RankCompression.stream p.B p.L p.publicSchedule (s.deposits (2*p.N))
    ps.Nodup ∧ ps.length = 2*p.N*(4*p.L) ∧
    (∀ a ∈ ps, InGrid n a) ∧ InGrid n (p.ask j) ∧
    ∀ t : p.Mark, s.deposits (p.focal t + 1) = p.deposits X t := by
  intro s ps
  have he : p.publicSchedule.length = 2*p.N*p.L := CyclicSchedule.stream_length _ _ _
  have hg : 8*p.publicSchedule.length+1 ≤ n := by
    rw [he]
    refine le_trans ?_ hn
    have h := Nat.mul_le_mul_right p.N (by omega : 16*p.L ≤ 32*(p.L+1))
    exact Nat.add_le_add_right ((le_of_eq (by ring : 8*(2*p.N*p.L) = 16*p.L*p.N)).trans h) _
  have extend : ∀ a, InGrid (8*p.publicSchedule.length+1) a → InGrid n a :=
    fun _ h => ⟨h.1,h.2.1.trans hg,h.2.2.1,h.2.2.2.trans hg⟩
  have hm : RankCompression.Matches p.publicSchedule (s.deposits (2*p.N)) :=
    CyclicSchedule.stream_matches p.bpos X le_rfl
  obtain ⟨hlen,hnd,hpts,hq,_⟩ := RankCompression.compressed_dominance p.bpos p.L hm (p.raw j)
  refine ⟨hnd, hlen.trans ?_, fun a ha => extend _ (hpts a ha), extend _ hq, ?_⟩
  · rw [show (s.deposits (2*p.N)).length = 2*p.N*p.L from
      CyclicSchedule.stream_length p.bpos X _]
    ring
  · intro t
    rw [p.focal_succ]
    rfl

theorem operation_count {n : ℕ} (fill : n ≤ 130*p.L*p.N)
    (fits : 2*p.N*(4*p.L+p.L) ≤ n) : p.operations ≤ n ∧ n ≤ 13*p.operations := by
  refine ⟨fits,fill.trans_eq ?_⟩
  unfold operations
  ring

end Params

/-- A fixed distribution on interleaved legal operation sequences.
The machine has persistent read/write queries and arbitrary finite tape weights. -/
theorem interleaved {W n : ℕ} (large : 2^16384 ≤ W) (even : Even W)
    (budget : side W (2^36) ≤ n) (width : n ≤ W^(128*W)) :
    ∃ p : Params, p.W = W ∧ 2^36 ≤ p.D ∧ 32*(p.L+1)*p.N+1 ≤ n ∧
      p.operations ≤ n ∧ n ≤ 13*p.operations ∧
      ∀ (A V : ℕ) (T : Type) [Fintype T] (μ : Law T) (F : T → p.Algorithm A V),
        A*V+1 ≤ 2^W →
        (∀ X Y j t, (2:ℝ)/3 ≤ μ.avg (fun r =>
          if (actualRun p (F r) X Y j t).2.1 = p.truth X t (Y (mark p t,j)) then 1 else 0)) →
        (n:ℝ)*(Real.log n/(1300*Real.log W))^(5/3:ℝ) ≤
          405600000 * (K:ℝ) * MQ.expected p μ F := by
  obtain ⟨p,hw,hd,hfit,hfill,hops,hscale⟩ := large_horizon large even budget width
  obtain ⟨hp1,hp2⟩ := p.operation_count hfill hops
  refine ⟨p,hw,hd,hfit,hp1,hp2,?_⟩
  intro A V T inst μ F pair ha
  rw [← hw] at pair
  have h := hscale.trans (absorb hd (MQ.randomized p μ F pair (MQ.of_pointwise p μ F ha)))
  have hn : (n:ℝ) ≤ 130*(p.L:ℝ)*p.N := by exact_mod_cast hfill
  have ht := MQ.total_nonneg p μ F
  have hn' := p.npos
  have hl := MQ.lp p
  refine (mul_le_mul hn h (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end RangeParity.Online
