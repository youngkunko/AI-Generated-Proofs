import RangeParity.Branches

/-!
# Moving a fixed sign into every analytical leaf

No branch decisions, guessed occurrences, or charged positives depend on
the sign. The public compiler need not know it.
-/
noncomputable section
namespace RangeParity.Branches.Tree

def scale : Tree → ℝ → Tree
  | .abort, _ => .abort
  | .leaf v, a => .leaf (a*v)
  | .forced n, a => .forced (n.scale a)
  | .split y n, a => .split (y.scale a) (n.scale a)

variable (t : Tree) (a : ℝ)

@[simp] theorem scale_depth : (t.scale a).depth = t.depth := by
  induction t <;> simp_all [scale, depth]

@[simp] theorem scale_needed : (t.scale a).needed = t.needed := by
  induction t <;> simp_all [scale, needed]

@[simp] theorem scale_result : (t.scale a).result = t.result.map (a * ·) := by
  induction t <;> simp_all [scale, result]

theorem scale_budget {J : ℕ} (h : t.result ≠ none → t.needed ≤ J) :
    (t.scale a).result ≠ none → (t.scale a).needed ≤ J := by
  intro hr
  rw [scale_needed]
  apply h
  intro he
  apply hr
  simp only [scale_result, he, Option.map_none]

theorem scale_bounded (ha : |a| ≤ 1) (ht : t.Bounded) :
    (t.scale a).Bounded := by
  induction t with
  | abort => trivial
  | leaf v =>
    change |a*v| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul ha (show |v| ≤ 1 from ht) (abs_nonneg v) zero_le_one).trans (by simp)
  | forced n ih => exact ih ht
  | split y n iy ino => exact ⟨iy ht.1, ino ht.2⟩

theorem scale_ideal : (t.scale a).ideal = a*t.ideal := by
  rw [ideal, ideal, scale_result]
  cases t.result <;> simp

@[simp] theorem scale_words (j e : ℕ) :
    (t.scale a).words j e = t.words j e := by
  induction t generalizing j e with
  | abort => rfl
  | leaf v => cases e <;> rfl
  | forced n ih => exact ih _ _
  | split y n iy ino => cases j <;> cases e <;> simp [words, scale, iy, ino]

theorem scale_read (w : List Bool) :
    (t.scale a).read w = (t.read w).map (a * ·) := by
  induction t generalizing w with
  | abort => rfl
  | leaf v => cases w <;> rfl
  | forced n ih => exact ih _
  | split y n iy ino =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [read, scale, iy, ino]

theorem scale_score (w : List Bool) : (t.scale a).score w = a*t.score w := by
  rw [score, score, scale_read]
  cases t.read w <;> simp

theorem scale_group (j e : ℕ) : (t.scale a).group j e = a*t.group j e := by
  simp only [group, scale_words, scale_score, Finset.mul_sum]

theorem scale_eval (j : ℕ) (P : ℕ → ℝ) : (t.scale a).eval j P = a*t.eval j P := by
  simp only [eval, scale_depth, scale_group, Finset.mul_sum, mul_assoc]

end RangeParity.Branches.Tree
