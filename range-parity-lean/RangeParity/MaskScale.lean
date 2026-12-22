import RangeParity.CompiledMask

/-!
# Explicit parameters for the verification sample

Use W^16 equally likely digits, one of them a hit. The cap for a depth d
and a batch size k equals d k W^122, since the epoch size is d k W^128.
All bounds hold for every dictionary of the advertised maximum size.
-/
noncomputable section
namespace RangeParity.CompiledMask
open Real

private theorem exp_half_le : exp (1 / 2) ≤ 2 := by
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le
    (x := 1 / 2) (by norm_num))
  norm_num at h
  linarith

private theorem mass_le (k v : ℕ) {W : ℕ} (hW : 4 ≤ W) :
    mass k v ≤ (W:ℝ)^(996*(k*v^3)) := by
  have hw : (4:ℝ) ≤ W := by exact_mod_cast hW
  have he : exp 1 ≤ W := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := 1) (by norm_num))
    norm_num at h
    linarith
  calc
    _ = (exp 1)^(996*(k*v^3)) := by
      rw [mass, ← Real.exp_nat_mul, Nat.cast_mul, mul_one]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _

private theorem square_le (v : ℕ) : v^2 ≤ v^3 := by
  by_cases h : v = 0
  · simp [h]
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)

theorem amplitude_le (k v : ℕ) {W digits : ℕ} (hW : 4 ≤ W) (hd : digits+1 = W^16) :
    amplitude k v (Fintype.card (Fin (digits+1)) : ℝ)⁻¹ ≤
      (W:ℝ)^(k*(4096*v^3)) := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  rw [amplitude, Fintype.card_fin, hd, Nat.cast_pow, inv_pow, div_inv_eq_mul,
    ← pow_mul]
  apply (mul_le_mul_of_nonneg_right (mass_le k v hW) (by positivity)).trans
  rw [← pow_add]
  apply pow_le_pow_right₀ hw
  have h := Nat.mul_le_mul_left k (square_le v)
  unfold J deg
  rw [← Nat.mul_assoc k 4096, Nat.mul_comm k 4096, Nat.mul_assoc]
  omega

private theorem payment {n cap W k v : ℕ}
    (hW : 4 ≤ W) (hv : v^3 ≤ W) (hn : n ≤ cap * W^11) (hc : 20000*k*W^2 ≤ cap) :
    ((k*(4096*v^3) : ℕ):ℝ) * W + n * ((W:ℝ)^16)⁻¹ ≤
      -10 * ((J k v):ℝ) + ((cap+1:ℕ):ℝ) * (1/2) := by
  have hw : (4:ℝ) ≤ W := by exact_mod_cast hW
  have hw0 : (0:ℝ) < W := by linarith
  have hgain : (n : ℝ) * ((W:ℝ)^16)⁻¹ ≤ (cap:ℝ)/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ)< (W:ℝ)^16)]
    have ht : (4:ℝ) ≤ (W:ℝ)^5 := hw.trans
      (le_self_pow₀ (by linarith) (by decide : 5 ≠ 0))
    calc
      _ ≤ (cap:ℝ) * W^11 := by exact_mod_cast hn
      _ = (cap:ℝ)/4 * W^11 * 4 := by ring
      _ ≤ (cap:ℝ)/4 * W^11 * W^5 :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hfirst : k * (4096*v^3) * W ≤ 4096 * (k * W^2) := by
    calc
      _ ≤ k * (4096*W)*W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))
      _ = _ := by ring
  have hlast : J k v ≤ k * W^2 := Nat.mul_le_mul_left k
    (((square_le v).trans hv).trans (le_self_pow₀ (by omega) (by decide : 2 ≠ 0)))
  have hsum : 4*(k * (4096*v^3) * W + 10*J k v) ≤ cap := by
    rw [Nat.mul_assoc 20000] at hc
    omega
  have hsum' : (4:ℝ)*(((k*(4096*v^3):ℕ):ℝ)* W + 10*((J k v):ℝ)) ≤ cap := by
    exact_mod_cast hsum
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hsum',hgain]

theorem slack_le {k v W digits n cap : ℕ} (hW : 4 ≤ W) (hd : digits+1 = W^16)
    (hv : v^3 ≤ W) (hn : n ≤ cap * W^11) (hc : 20000*k*W^2 ≤ cap) :
    let p := (Fintype.card (Fin (digits+1)) : ℝ)⁻¹
    amplitude k v p * ((1+p)^n / 2^(cap+1)) ≤ tail k v := by
  intro p
  have hp : p = ((W:ℝ)^16)⁻¹ := by simp only [p, Fintype.card_fin, hd, Nat.cast_pow]
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have h₁ : amplitude k v p ≤ exp (((k*(4096*v^3) : ℕ):ℝ) * W) := by
    rw [Real.exp_nat_mul]
    have h : (W:ℝ) ≤ exp W := by linarith [Real.add_one_le_exp (W:ℝ)]
    exact (amplitude_le k v hW hd).trans (pow_le_pow_left₀ (by positivity) h _)
  have h₂ : (1+p)^n ≤ exp ((n:ℝ)*p) := by
    rw [Real.exp_nat_mul, add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) _
  have h₃ : exp (((cap+1:ℕ):ℝ) * (1/2)) ≤ 2^(cap+1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_half_le _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), tail]
  apply (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hp]
  exact payment hW hv hn hc

theorem epoch_slack {k v W digits n d : ℕ} (hW : 4 ≤ W) (hd : digits+1 = W^16)
    (hv : v^3 ≤ W) (hn : n ≤ d*k*W^128 * W^5) (hdp : 0 < d) :
    let p := (Fintype.card (Fin (digits+1)) : ℝ)⁻¹
    amplitude k v p * ((1+p)^n / 2^(d*k*W^122+1)) ≤ tail k v := by
  apply slack_le hW hd hv
  · exact hn.trans_eq (by rw [Nat.mul_assoc (d*k), Nat.mul_assoc (d*k) (W^122), ← pow_add, ← pow_add])
  · have hpow : 20000 ≤ W^120 := (show 20000 ≤ 4^120 by decide).trans
      (Nat.pow_le_pow_left hW _)
    calc
      _ ≤ W^120 * k * W^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = k * W^122 := by rw [Nat.mul_comm (W^120), Nat.mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hdp)

/-- The same cap and digit space give the numerical room required by the
first replay coupling. No additional choice of budgets is needed. -/
theorem epoch_room {k W digits n d : ℕ} (hW : 4 ≤ W) (hd : digits+1 = W^16)
    (hk : 0 < k) (hn : n ≤ d*k*W^128 * W^5) (hdp : 0 < d) :
    let p := (Fintype.card (Fin (digits+1)) : ℝ)⁻¹
    (1+p)^n / 2^(d*k*W^122+1) ≤ (1:ℝ)/400 := by
  intro p
  have hs := epoch_slack hW hd (v := 1) (by norm_num; omega) hn hdp
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [Fintype.card_fin]
    exact inv_le_one_of_one_le₀ (by simp)
  have hamp : 1 ≤ amplitude k 1 p := by
    unfold amplitude mass
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hp.le hp').trans (Real.one_le_exp (by positivity))
  apply (le_mul_of_one_le_left (by positivity) hamp).trans
  apply hs.trans
  have hbase : (400:ℝ) ≤ exp 10 := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have he := pow_le_pow_left₀ (by norm_num) h 10
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith
  have hlast : (1:ℝ) ≤ J k 1 := by
    exact_mod_cast (show 1 ≤ J k 1 by simpa [J] using hk)
  unfold tail
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  apply hbase.trans
  exact Real.exp_le_exp.mpr (by linarith only [hlast])

end RangeParity.CompiledMask
