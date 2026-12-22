import RangeParity.Scale

/-! Numeric separation between a signed decoder and the moment. -/

noncomputable section
namespace RangeParity.Separation

/-- Pay the cost of all candidate messages before taking the root. -/
theorem incompatible {c W B : ℝ} {A k r m g : ℕ}
    (hW : 1 < W) (hk : 0 < k) (hr : 0 < r)
    (hc : 0 ≤ c)
    (signal : 1 ≤ c * W ^ (k * A))
    (moment : c ^ r ≤ m * B)
    (envelope : (m:ℝ) * B * W ^ (k * g * r) ≤ 1)
    (gap : A < g) : False := by
  have hc' : 0 < c := by
    by_contra! h
    have h0 := le_antisymm h hc
    rw [h0, zero_mul] at signal
    norm_num at signal
  have hw : 0 < W := by linarith
  have hcmp : W ^ (k * A * r) < W ^ (k * g * r) :=
    pow_lt_pow_right₀ hW (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left gap hk) hr)
  have hx : 1 ≤ c ^ r * W ^ (k * A * r) := by
    rw [pow_mul W (k * A), ← mul_pow]
    simpa using pow_le_pow_left₀ (zero_le_one' ℝ) signal r
  exact (lt_irrefl (1:ℝ)) (calc
    (1:ℝ) ≤ c ^ r * W ^ (k * A * r) := hx
    _ < c ^ r * W ^ (k * g * r) := mul_lt_mul_of_pos_left hcmp (pow_pos hc' _)
    _ ≤ m * B * W ^ (k * g * r) := mul_le_mul_of_nonneg_right moment (by positivity)
    _ ≤ 1 := envelope)

/-- The replay amplitude costs C v³ per query. The moment allows g. -/
theorem gap {v D R C g : ℕ}
    (hR : 0 < R) (hv : 0 < v)
    (hsmall : 4 * R * (C + 1) * v ^ 3 ≤ D)
    (hlarge : D ≤ R * g) :
    C * v^3 + 1 < g := by
  have hh : 1 ≤ v ^ 3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hv.ne')
  have hn : 0 ≤ (C:ℕ) * v^3 := Nat.zero_le _
  have h1 : C * v^3 + 1 < 4 * (C+1) * v^3 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := R)
  calc
    R * (C * v^3 + 1) < R * (4 * (C+1) * v^3) := Nat.mul_lt_mul_of_pos_left h1 hR
    _ = 4 * R * (C+1) * v^3 := by ring
    _ ≤ D := hsmall
    _ ≤ R * g := hlarge

end RangeParity.Separation

