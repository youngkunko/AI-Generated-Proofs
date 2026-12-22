import RangeParity.BatchFilter
import RangeParity.GuessCount
import RangeParity.SecondMask
import RangeParity.UniformMask

/-! A single global polynomial and one public compiler work for all rows.
The evaluator takes only a possibly overflowing sampled dictionary. -/
noncomputable section
namespace RangeParity.CompiledMask
open Compile MaskImplementation Finset Real
variable {k v : ℕ} {A V : Type} [DecidableEq A]

abbrev N (k v : ℕ) := k * (v^2)^2
abbrev J (k v : ℕ) := k * v^2
abbrev deg (k v : ℕ) := 165 * (k*v^3)
def mass (k v : ℕ) := exp (996 * ((k*v^3 : ℕ):ℝ))
def amplitude (k v : ℕ) (p : ℝ) := mass k v / p ^ (J k v + deg k v)
def tail (k v : ℕ) := exp (-10 * ((J k v):ℝ))
def positions (k v : ℕ) := (univ : Finset (Fin (N k v))).toList
theorem len (k v : ℕ) : (positions k v).length = N k v := by simp [positions]

structure FilterData (k v : ℕ) where
  I : Type
  [inst : Fintype I]
  coeff : I → ℝ
  pos : I → Finset (Fin (N k v))
  P : ℕ → ℝ
  expansion : ∀ d : Finset (Fin (N k v)), P d.card = ∑ i, if pos i ⊆ d then coeff i else 0
  degree : ∀ i, (pos i).card ≤ deg k v
  bound : ∑ i, |coeff i| ≤ exp (993 * ((k*v^3:ℕ):ℝ))
  error : ∀ t : Branches.Tree, t.depth ≤ N k v → (t.result ≠ none → t.needed ≤ J k v) →
    t.Bounded → |t.eval (J k v) P - t.ideal| ≤ tail k v

attribute [instance] FilterData.inst

theorem exists_filter (hk : 0 < k) (hv : 0 < v) : Nonempty (FilterData k v) := by
  obtain ⟨p, _, _, ⟨I, f, c, r, ex, hd, hb⟩, he⟩ := batch_filter hk hv
  exact ⟨⟨I, c, r, fun e => p.eval (e:ℝ), ex, hd, hb, he⟩⟩

def packet (mem : A → Option V) (budget : ℕ) (S : Finset A) :=
  if budget < S.card then none else some (restrict mem S)

namespace FilterData
variable (F : FilterData k v)
def terms := Program.guesses (positions k v) (J k v) ×ˢ (univ : Finset F.I)
abbrev Index := Finset (Fin (N k v)) × F.I
def c (z : F.Index) := F.coeff z.2
def plan (t : Program A V) (z : F.Index) := t.plan (positions k v) z.1 (F.pos z.2)
theorem requests (t : Program A V) (mem : A → Option V) (z : F.Index) (hz : z ∈ F.terms) :
    (need ((F.plan t z).run mem)).card ≤ J k v + deg k v := by
  exact (t.requests mem _ _ _).trans (Nat.add_le_add
    ((Program.mem_guesses _ _ _).mp (mem_product.mp hz).1).2 (F.degree z.2))

theorem total (hk : 0 < k) (hv : 0 < v) : ∑ z ∈ F.terms, |F.c z| ≤ mass k v := by
  unfold terms c
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]
  refine (mul_le_mul (Program.guesses_bound (positions k v) (nodup_toList _) (len k v) hk hv)
    F.bound (by positivity) (by positivity)).trans_eq ?_
  unfold mass
  rw [← Real.exp_add]
  congr 1
  ring

def read (p : ℝ) (t : Program A V) : Option (A → Option V) → ℝ
  | none => 0
  | some d => ∑ z ∈ F.terms, F.c z * invert p ((F.plan t z).run d)

theorem read_eq (p : ℝ) (t : Program A V) (mem : A → Option V) (budget : ℕ) (S : Finset A) :
    F.read p t (packet mem budget S) =
      capped budget (decoder p mem F.terms F.c (F.plan t)) S := by
  unfold packet capped
  split <;> rfl

theorem bounded (hk : 0 < k) (hv : 0 < v) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (t : Program A V) (mem : A → Option V) (ht : (t.tree mem).Bounded)
    (budget : ℕ) (S : Finset A) :
    |F.read p t (packet mem budget S)| ≤ amplitude k v p := by
  rw [F.read_eq, capped]
  split
  · unfold amplitude mass
    rw [abs_zero]
    positivity
  · exact abs_decoder_le hp hp' _ _ _ _ _ _ (F.requests t mem)
      (fun z _ => t.values mem _ _ _ ht) (F.total hk hv)

theorem accurate (hk : 16 ≤ k) (hv : 0 < v) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (t : Program A V) (mem : A → Option V) (ht : Program.Within mem (N k v) (J k v) t)
    (xs : List A) (hn : xs.Nodup) (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (budget : ℕ) (slack : amplitude k v p * ((1+p)^xs.length / 2^(budget+1)) ≤ tail k v) :
    |Mask.expect p xs (fun S => F.read p t (packet mem budget S)) - (t.tree mem).ideal| ≤
      (58/100:ℝ)^k/8 := by
  have hk' : 0 < k := by omega
  have h := F.error _ ht.1 ht.2.2 ht.2.1
  rw [← t.expand mem (positions k v) (J k v) univ F.coeff F.pos F.P (nodup_toList _)
    (by rw [len]; exact ht.1) F.expansion] at h
  have he := capped_decoder_bound hp hp' hn hs F.terms F.c (F.plan t) _ budget _ _ _
    (F.requests t mem) (fun _ _ => t.values mem _ _ _ ht.2.1) (F.total hk' hv) h
  simp_rw [F.read_eq]
  refine he.trans ((add_le_add_right ((mul_le_mul_of_nonneg_left
    (Verification.overflow_bound hp.le hp' hn budget) (by unfold amplitude mass; positivity)).trans slack) _).trans ?_)
  rw [← two_mul]
  exact SecondMask.decay hk hv

end FilterData
end RangeParity.CompiledMask
