import RangeParity.Verification
import RangeParity.Damping
import RangeParity.Experiment

/-! The expansion concerns a fixed input, selector and batch, before
the last mask is sampled. The presentation accounts for advice separately. -/
noncomputable section
namespace RangeParity.SecondMask
open RangeParity.Mask RangeParity.MaskImplementation

structure Expansion (k v : ℕ) (target estimate : ℝ) where
  tree : Branches.Tree
  depth : tree.depth ≤ k * (v^2)^2
  needed : tree.result ≠ none → tree.needed ≤ k * v^2
  bounded : tree.Bounded
  ideal : tree.ideal = target
  p : ℝ
  pos : 0 < p
  prob : p ≤ 1
  addresses : ℕ
  words : ℕ
  count : ℕ
  xs : List (Fin addresses)
  nodup : xs.Nodup
  mem : Fin addresses → Option (Fin words)
  support : ∀ a, mem a ≠ none → a ∈ xs.toFinset
  coeff : Fin count → ℝ
  plans : Fin count → Plan (Fin addresses) (Fin words)
  d : ℕ
  budget : ℕ
  L : ℝ
  nonneg : 0 ≤ L
  requests : ∀ i ∈ Finset.univ, (need ((plans i).run mem)).card ≤ d
  values : ∀ i ∈ Finset.univ, |value ((plans i).run mem)| ≤ 1
  mass : ∑ i, |coeff i| ≤ L
  expand : (∑ i, coeff i * value ((plans i).run mem)) =
    tree.eval (k*v^2) (fun e => (Damping.P (k*(v^2)^2) (k*v^2)).eval (e:ℝ))
  tape : expect p xs (capped budget (decoder p mem Finset.univ coeff plans)) = estimate
  slack : L / p ^ d * ((1+p)^xs.length / 2^(budget+1)) ≤
    Real.exp (-10 * ((k*v^2:ℕ):ℝ))

theorem decay {k v : ℕ} (hk : 16 ≤ k) (hv : 0 < v) :
    2 * Real.exp (-10 * ((k*v^2:ℕ):ℝ)) ≤ (58/100:ℝ)^k/8 := by
  have hkv : k ≤ k*v^2 := Nat.le_mul_of_pos_right k (by positivity)
  have hle : Real.exp (-10 * ((k*v^2:ℕ):ℝ)) ≤ (Real.exp (-10))^k := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [show (k:ℝ) ≤ (↑(k*v^2:ℕ):ℝ) by exact_mod_cast hkv]
  have hh : Real.exp (-10) * 4 ≤ (58/100:ℝ) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 10]
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.exp (-10) * 4 by positivity) hh k
  rw [mul_pow] at hp
  have hl : (16:ℝ) ≤ 4^k := (show (16:ℝ) ≤ 4^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hq := mul_le_mul_of_nonneg_left hl (pow_pos (Real.exp_pos (-10)) k).le
  linarith only [hle, hp, hq]

theorem Expansion.error {k v : ℕ} {target estimate : ℝ}
    (z : Expansion k v target estimate) (hk : 16 ≤ k) (hv : 0 < v) :
    |estimate - target| ≤ (58/100:ℝ)^k/8 := by
  have hk' : 0 < k := by omega
  have hj : 0 < k*v^2 := by positivity
  have h := Verification.signed_mask_error z.pos z.prob z.xs z.nodup z.mem z.support
    Finset.univ z.coeff z.plans z.d z.budget z.L _ z.nonneg z.requests z.values z.mass
    z.tree (k*(v^2)^2) (k*v^2) (fun e => (Damping.P (k*(v^2)^2) (k*v^2)).eval (e:ℝ))
    z.depth z.needed z.bounded (by simp only [Nat.cast_zero]; exact Damping.P_zero hj) (Damping.P_tail hj) z.expand
  rw [z.tape, z.ideal] at h
  linarith only [h, z.slack, decay hk hv]

end RangeParity.SecondMask
