import RangeParity.Arena
import RangeParity.CyclicSchedule
import RangeParity.WindowCost
import RangeParity.Execution

/-! # The input law on actual dynamic machines

Use 2D layers of deposits in every round. The focal query is sampled
independently after the insertions at a uniformly marked round. The extra
parameter σ may carry both machine coins and a sequence of earlier queries.
It is independent of the deposited bits and of the stopping time.
-/
noncomputable section
namespace RangeParity.Online
open Finset Geometry ExposureDigits Moment WindowCost Execution

structure Params where
  W : ℕ
  D : ℕ
  large : 2^16384 ≤ W
  even : Even W
  wide : 2 ≤ W
  deep : K ≤ D
  fits : 2*D ≤ W
  N : ℕ
  horizon : steps (W^128) D ≤ N

namespace Params
variable (p : Params)
def B := p.W^128
def L := 2*p.D
abbrev Table := CyclicSchedule.Bits (2*p.N) p.L
abbrev Mark := Fin p.N
abbrev Coord := Query p.L p.B
def q := Fintype.card p.Coord - 1
abbrev Ask := Fin (p.q+1)
abbrev Algorithm (A V : ℕ) := Machine (Fin A) (Fin V) (Fin (2^p.W))
theorem dpos : 8192 ≤ p.D := le_trans (by decide : 8192 ≤ K) p.deep
theorem bwide : 2 ≤ p.B := p.wide.trans
  (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) p.wide) (by decide : 128 ≠ (0:ℕ)))
theorem bpos : 0 < p.B := lt_of_lt_of_le (by decide : 0 < 2) p.bwide
theorem npos : 0 < p.N := lt_of_lt_of_le (steps_pos p.bpos _) p.horizon
instance : NeZero p.N := ⟨p.npos.ne'⟩
instance : NeZero p.B := ⟨p.bpos.ne'⟩

def coords : p.Ask ≃ p.Coord := (enum p.Coord).symm
def raw (j : p.Ask) := coordinates (p.coords j)
def publicSchedule := CyclicSchedule.schedule p.bpos (2*p.N) p.L
def deposits (X : p.Table) (t : p.Mark) := CyclicSchedule.stream p.bpos X (stop t)
def points (X : p.Table) (t : p.Mark) :=
  RankCompression.stream p.B p.L p.publicSchedule (p.deposits X t)
def ask (j : p.Ask) := RankCompression.query p.B p.L p.publicSchedule (p.raw j)
def truth (X : p.Table) (t : p.Mark) (j : p.Ask) :=
  dominanceParity (p.ask j) (p.points X t)
def focal (t : p.Mark) := p.N + t.val
theorem focal_succ (t : p.Mark) : p.focal t + 1 = stop t := by unfold focal stop; omega
theorem matchesPrefix (X : p.Table) (t : p.Mark) :
    RankCompression.Matches p.publicSchedule (p.deposits X t) :=
  CyclicSchedule.stream_matches p.bpos _ (stop_bounds t).2

theorem grid (X : p.Table) (t : p.Mark) (j : p.Ask) {n : ℕ} (hn : 32*(p.L+1)*p.N+1 ≤ n) :
    (p.points X t).Nodup ∧ (p.points X t).length + 1 ≤ n ∧
    (∀ a ∈ p.points X t, InGrid n a) ∧ InGrid n (p.ask j) := by
  have he : p.publicSchedule.length = 2*p.N*p.L := CyclicSchedule.stream_length _ _ _
  have hg : 8*p.publicSchedule.length+1 ≤ n := by
    rw [he]
    refine le_trans ?_ hn
    change 8*(2*p.N*p.L)+1 ≤ 32*(p.L+1)*p.N+1
    have h := Nat.mul_le_mul_right p.N (by omega : 16*p.L ≤ 32*(p.L+1))
    exact Nat.add_le_add_right ((le_of_eq (by ring : 8*(2*p.N*p.L) = 16*p.L*p.N)).trans h) _
  have extend : ∀ a, InGrid (8*p.publicSchedule.length+1) a → InGrid n a :=
    fun _ h => ⟨h.1,h.2.1.trans hg,h.2.2.1,h.2.2.2.trans hg⟩
  obtain ⟨hlen,hnd,hpts,hq,_⟩ := RankCompression.compressed_dominance p.bpos p.L
    (p.matchesPrefix X t) (p.raw j)
  refine ⟨hnd, ?_, fun a ha => extend _ (hpts a ha), extend _ hq⟩
  unfold points
  rw [hlen]
  have := RankCompression.matches_length (p.matchesPrefix X t)
  omega

def last (i : ℕ) (t : p.Mark) := stop t - WindowCost.offset p.B i
def first (i : ℕ) (t : p.Mark) := p.last i t - size p.B i
theorem bounds {i : ℕ} (hi : i ∈ epochs p.D) (t : p.Mark) :
    p.first i t < p.last i t ∧ p.first i t + size p.B i = p.last i t ∧
      p.last i t ≤ stop t := by
  have hf : WindowCost.offset p.B i + size p.B i ≤ p.N := (fits_epoch p.wide p.fits hi).trans p.horizon
  have hs := (stop_bounds t).1
  have hp := size_pos p.bpos (epoch_bounds (by have := p.dpos; omega) p.fits hi).1
  unfold first last
  omega

def segment {i : ℕ} (hi : i ∈ epochs p.D) (t : p.Mark) :
    CyclicSchedule.Window p.B (2*p.N) p.L i where
  start := p.first i t
  hd := (epoch_bounds (by have := p.dpos; omega) p.fits hi).1
  hℓ := (mem_Ico.mp hi).2.le
  fit := ((p.bounds hi t).2.1.le.trans (p.bounds hi t).2.2).trans (stop_bounds t).2

def writer (t : p.Mark) (j : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ i ∈ epochs p.D, j ∈ window p.B i (stop t) then some h.choose else none

theorem writer_eq {t : p.Mark} {i j : ℕ} (hi : i ∈ epochs p.D)
    (h : j ∈ window p.B i (stop t)) : p.writer t j = some i := by
  unfold writer
  split
  · rename_i ex
    have h' := ex.choose_spec.2
    congr 1
    rcases lt_trichotomy ex.choose i with lt|eq|gt
    · exact (disjoint_left.mp (window_disjoint p.B (stop t) lt) h' h).elim
    · exact eq
    · exact (disjoint_left.mp (window_disjoint p.B (stop t) gt) h h').elim
  · exact False.elim (by rename_i hn; exact hn ⟨i,hi,h⟩)

variable {σ : Type}
abbrev Source (σ : Type) := σ × p.Table
abbrev Hist (σ : Type) := p.Source σ × p.Mark
abbrev Remainder (i : ℕ) := Fin (2*p.N*p.L - count p.W i) → Bool
abbrev Public (σ : Type) (i : ℕ) := (σ × p.Remainder i) × p.Mark

def split {i : ℕ} (hi : i ∈ epochs p.D) :
    p.Hist σ ≃ p.Public σ i × (Fin (count p.W i) → Bool) where
  toFun h :=
    let y := (p.segment hi h.2).split p.bpos h.1.2
    (((h.1.1,y.1),h.2),y.2)
  invFun y :=
    ((y.1.1.1, ((p.segment hi y.1.2).split p.bpos).symm (y.1.1.2, y.2)), y.1.2)
  left_inv := by intro h; simp
  right_inv := by intro y; simp

def rest {i : ℕ} (hi : i ∈ epochs p.D) (u : p.Public σ i) :=
  (p.segment hi u.2).rest p.bpos u.1.2 (stop u.2)

theorem perm {i : ℕ} (hi : i ∈ epochs p.D) (x : p.Hist σ) :
    (p.deposits x.1.2 x.2).Perm (allEdges p.B i (cycleLabels p.bpos (edgeAlphabet i p.B)
      (p.split hi x).2) ++ p.rest hi (p.split hi x).1) := by
  have ht := (p.bounds hi x.2).2.1.le.trans (p.bounds hi x.2).2.2
  let e := (p.segment hi x.2).split p.bpos
  have h := (p.segment hi x.2).perm p.bpos (e x.1.2).1 (e x.1.2).2 (b := stop x.2) ht
  dsimp only [e] at h
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h

def stream (past : σ → ℕ → Option Point) (u : p.Source σ) : Execution.Stream where
  B := p.B
  ℓ := p.L
  schedule := p.publicSchedule
  ds := CyclicSchedule.round p.bpos u.2
  qs := past u.1

def zeroed {i : ℕ} (hi : i ∈ epochs p.D) (u : p.Public σ i) : p.Source σ :=
  (u.1.1, ((p.segment hi u.2).split p.bpos).symm (u.1.2, fun _ => false))

theorem before {A V : ℕ} (M : σ → p.Algorithm A V) (past : σ → ℕ → Option Point)
    {i : ℕ} (hi : i ∈ epochs p.D) (x : p.Hist σ) :
    (M x.1.1).start (p.stream past (p.zeroed hi (p.split hi x).1)) (p.first i x.2) =
    (M x.1.1).start (p.stream past x.1) (p.first i x.2) := by
  refine (M x.1.1).start_congr (s := p.stream past (p.zeroed hi (p.split hi x).1))
    (t := p.stream past x.1) rfl rfl rfl ?_ (fun _ _ => rfl)
  intro j hj
  let e := (p.segment hi x.2).split p.bpos
  have h := (p.segment hi x.2).before_round p.bpos (e x.1.2).1 (fun _ => false)
    (e x.1.2).2 (j := j) hj
  dsimp only [e] at h
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h

end Params
end RangeParity.Online
