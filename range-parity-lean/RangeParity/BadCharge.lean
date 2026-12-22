import RangeParity.Run

/-!
# Charging histories that violate the epoch memory bounds

Work with the original finite probability law. The scalar a absorbs the
constants in the two window estimates and uses ℓ ≤ W. A later write costs
at most ρW bits and registers and headers cost at most another ρW bits.
The data supplied here concern the original program, before sampling.
No independence between the epoch events or the query cost is required.
-/

noncomputable section
namespace RangeParity.BadCharge
open Finset
open scoped Classical

/-- The actual query charge plus an integer penalty only on invalid histories. -/
def probes (D q : ℕ) (valid : Bool) : ℕ :=
  q + if valid then 0 else D * (D+1) + 1

theorem le_probes (D q : ℕ) (ok : Bool) : q ≤ probes D q ok :=
  Nat.le_add_right _ _

theorem valid_of_cap {D q h : ℕ} {ok : Bool} (hh : h ≤ D)
    (hs : probes D q ok ≤ D * (h+1)) : ok = true := by
  have hle := hs.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hh 1))
  cases ok
  · simp only [probes, Bool.false_eq_true, if_false] at hle
    omega
  · rfl

theorem valid_of_short {D q K v : ℕ} {ok : Bool} (hK : 0 < K) (hv : 0 < v)
    (scale : K * v^3 ≤ D) (hs : probes D q ok ≤ D * (v^2+1)) : ok = true := by
  have hh : v^2 ≤ D := (Nat.pow_le_pow_right hv (show 2 ≤ 3 by decide)).trans
    ((Nat.le_mul_of_pos_left _ hK).trans scale)
  exact valid_of_cap hh hs

/-- The actual query also fits the W² cutoff at the scale used by the
certificate theorem. K ≥ 2 gives a finite statement without a limit. -/
theorem valid_and_short {D q K v W : ℕ} {ok : Bool} (hK : 2 ≤ K) (hv : 0 < v)
    (scale : K * v^3 ≤ D) (hD : D ≤ W)
    (hs : probes D q ok ≤ D * (v^2+1)) : ok = true ∧ q ≤ W^2 := by
  have hvv : v^2 ≤ v^3 := Nat.pow_le_pow_right hv (by decide)
  have hpos : 0 < v^3 := Nat.pow_pos hv
  have hh : v^2+1 ≤ 2*v^3 := by omega
  have hle := hh.trans ((Nat.mul_le_mul_right _ hK).trans scale)
  refine ⟨valid_of_short (by omega : 0 < K) hv scale hs, ?_⟩
  rw [pow_two]
  exact (le_probes _ _ _).trans (hs.trans (Nat.mul_le_mul hD (hle.trans hD)))

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Finset ℕ} {W a ρ : ℝ}

/-- The window bounds are E[window] ≤ sᵢ W a and
E[later] ≤ sᵢ W a / W^128, the latter with the denominator cleared.
The minimum size condition is sᵢ ≥ B² where B = W^128. -/
structure Work (μ : Law Ω) (E : Finset ℕ) (W a ρ : ℝ) where
  size : ℕ → ℝ
  window : ℕ → Ω → ℝ
  later : ℕ → Ω → ℝ
  changes : ℕ → Ω → ℝ
  patch : ℕ → Ω → ℝ
  large : 1 ≤ W
  epochs : (E.card : ℝ) ≤ W
  cost_nonneg : 0 ≤ a
  bits_nonneg : 0 ≤ ρ
  size_lower : ∀ i ∈ E, W^256 ≤ size i
  window_nonneg : ∀ i ∈ E, ∀ x, 0 ≤ window i x
  later_nonneg : ∀ i ∈ E, ∀ x, 0 ≤ later i x
  charge_changes : ∀ i ∈ E, ∀ x, changes i x ≤ window i x
  charge_patch : ∀ i ∈ E, ∀ x, patch i x ≤ ρ * W * (later i x + 1)
  window_bound : ∀ i ∈ E, μ.avg (window i) ≤ size i * W * a
  later_bound : ∀ i ∈ E, μ.avg (later i) * W^128 ≤ size i * W * a

private theorem mono_avg (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

private theorem add_avg (μ : Law Ω) (f g : Ω → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [Law.avg, mul_add, sum_add_distrib]

private theorem mul_avg (μ : Law Ω) (b : ℝ) (f : Ω → ℝ) :
    μ.avg (fun x => b * f x) = b * μ.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_mul (μ : Law Ω) (f : Ω → ℝ) (b : ℝ) :
    μ.avg (fun x => f x * b) = μ.avg f * b := by
  simp only [Law.avg, sum_mul, mul_assoc]

private theorem avg_one (μ : Law Ω) : μ.avg (fun _ => 1) = 1 := by
  simpa only [Law.avg, mul_one] using μ.total

namespace Work
variable (z : Work μ E W a ρ)

/-- The global test is on actual memory differences and encoded patch bits.
The second test uses a cleared denominator, W⁴ · bits ≤ sᵢ. -/
def ValidAt (i : ℕ) (x : Ω) : Prop :=
  z.changes i x ≤ z.size i * W^5 ∧ W^4 * z.patch i x ≤ z.size i

def valid (x : Ω) : Bool := decide (∀ i ∈ E, z.ValidAt i x)

def loss (i : ℕ) (x : Ω) : ℝ := if z.ValidAt i x then 0 else 1

def flag (x : Ω) : ℝ := if z.valid x then 0 else 1

theorem loss_nonneg (i : ℕ) (x : Ω) : 0 ≤ z.loss i x := by
  unfold loss
  split <;> norm_num

theorem flag_le (x : Ω) : z.flag x ≤ ∑ i ∈ E, z.loss i x := by
  unfold flag
  split
  · exact sum_nonneg fun i _ => z.loss_nonneg i x
  · rename_i h
    simp only [valid, decide_eq_true_eq] at h
    push_neg at h
    obtain ⟨i,hi,hbad⟩ := h
    have hlo : z.loss i x = 1 := if_neg hbad
    rw [← hlo]
    exact single_le_sum (fun j _ => z.loss_nonneg j x) hi

/-- Pointwise simultaneous Markov estimate with no conditional averages. -/
theorem loss_charge {i : ℕ} (hi : i ∈ E) (x : Ω) :
    z.loss i x * (z.size i * W^5) ≤
      z.window i x + ρ * ((z.later i x + 1) * W^10) := by
  have hw := z.window_nonneg i hi x
  have hl := z.later_nonneg i hi x
  have hρ := z.bits_nonneg
  have hW := z.large
  have hpos : 0 ≤ W := by linarith
  unfold loss
  split
  · rw [zero_mul]
    positivity
  · rename_i h
    rw [one_mul]
    unfold ValidAt at h
    by_cases hc : z.changes i x ≤ z.size i * W^5
    · have hp : z.size i ≤ W^4 * z.patch i x := le_of_not_ge fun he => h ⟨hc,he⟩
      apply le_add_of_nonneg_of_le hw
      calc
        _ ≤ W^4 * (ρ * W * (z.later i x + 1)) * W^5 :=
          mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left
            (z.charge_patch i hi x) (by positivity))) (by positivity)
        _ = _ := by ring
    · exact le_add_of_le_of_nonneg ((le_of_not_ge hc).trans (z.charge_changes i hi x))
        (by positivity)

theorem loss_bound {i : ℕ} (hi : i ∈ E) :
    μ.avg (z.loss i) * W^4 ≤ a + ρ * (a+1) := by
  have hW := z.large
  have hw : 0 < W := by linarith
  have hρ := z.bits_nonneg
  have hs : 0 < z.size i := lt_of_lt_of_le (by positivity) (z.size_lower i hi)
  have hl : 0 ≤ μ.avg (z.later i) := sum_nonneg fun x _ =>
    mul_nonneg (μ.nonneg x) (z.later_nonneg i hi x)
  have hc := mono_avg μ (z.loss_charge hi)
  rw [avg_mul, add_avg, mul_avg, avg_mul, add_avg, avg_one] at hc
  have h1 : μ.avg (z.later i) * W^10 ≤ z.size i * W * a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (show 10 ≤ 128 by decide)) hl).trans
      (z.later_bound i hi)
  have h2 : W^10 ≤ z.size i * W :=
    (pow_le_pow_right₀ hW (show 10 ≤ 256 by decide)).trans
      ((z.size_lower i hi).trans (le_mul_of_one_le_right hs.le hW))
  have ht : (μ.avg (z.later i) + 1) * W^10 ≤ z.size i * W * a + z.size i * W := by
    rw [add_mul, one_mul]
    exact add_le_add h1 h2
  apply le_of_mul_le_mul_right _ (mul_pos hs hw)
  calc
    _ = μ.avg (z.loss i) * (z.size i * W^5) := by ring
    _ ≤ _ := hc
    _ ≤ z.size i * W * a + ρ * (z.size i * W * a + z.size i * W) :=
      add_le_add (z.window_bound i hi) (mul_le_mul_of_nonneg_left ht hρ)
    _ = _ := by ring


theorem prob_bound_mul : μ.avg z.flag * W^3 ≤ a + ρ * (a+1) := by
  have hW := z.large
  have hw : 0 < W := by linarith
  have ha := z.cost_nonneg
  have hρ := z.bits_nonneg
  have hu : μ.avg z.flag ≤ ∑ i ∈ E, μ.avg (z.loss i) := by
    apply (mono_avg μ z.flag_le).trans_eq
    unfold Law.avg
    simp only [mul_sum]
    rw [sum_comm]
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = μ.avg z.flag * W^4 := by ring
    _ ≤ (∑ i ∈ E, μ.avg (z.loss i)) * W^4 :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ ∑ _i ∈ E, (a + ρ * (a+1)) := by
      rw [sum_mul]
      exact sum_le_sum fun _ hi => z.loss_bound hi
    _ = (E.card : ℝ) * (a + ρ * (a+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ W * (a + ρ * (a+1)) := mul_le_mul_of_nonneg_right z.epochs (by positivity)
    _ = _ := by ring

/-- A single bad event over all epochs. -/
theorem prob_bound : μ.avg z.flag ≤ (a + ρ * (a+1)) / W^3 := by
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one z.large
  exact (le_div_iff₀ (by positivity : 0 < W^3)).mpr z.prob_bound_mul

include z in
theorem penalty_bound :
    ((E.card : ℝ) * ((E.card : ℝ) + 1) + 1) ≤ 3 * W^2 := by
  have hW := z.large
  have hD := z.epochs
  have hw : 0 ≤ W := by linarith
  have hd : 0 ≤ (E.card : ℝ) := by positivity
  have h := mul_le_mul hD (add_le_add_left hD 1) (by positivity) hw
  nlinarith

def charge (Q : Ω → ℕ) (x : Ω) := probes E.card (Q x) (z.valid x)

theorem charge_identity (Q : Ω → ℕ) :
    μ.avg (fun x => (z.charge Q x : ℝ)) =
      μ.avg (fun x => (Q x : ℝ)) +
        ((E.card : ℝ) * ((E.card : ℝ)+1) + 1) * μ.avg z.flag := by
  rw [← mul_avg, ← add_avg]
  congr 1
  funext x
  by_cases h : z.valid x = true <;> simp [charge, probes, flag, h]

/-- Explicit expected overhead. Bad histories stay in the original law, so
the law of the hidden bits in the moment bound remains unchanged. -/
theorem charge_bound (Q : Ω → ℕ) :
    μ.avg (fun x => (z.charge Q x : ℝ)) ≤
      μ.avg (fun x => (Q x : ℝ)) + 3 * (a + ρ * (a+1)) / W := by
  rw [z.charge_identity]
  apply add_le_add_left
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one z.large
  have hflag : 0 ≤ μ.avg z.flag := by
    apply sum_nonneg
    intro x _
    apply mul_nonneg (μ.nonneg x)
    unfold flag
    split <;> norm_num
  apply (le_div_iff₀ hw).mpr
  calc
    _ ≤ (3 * W^2 * μ.avg z.flag) * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z.penalty_bound hflag) hw.le
    _ = 3 * (μ.avg z.flag * W^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left z.prob_bound_mul (by norm_num)

theorem valid_of_charge {Q : Ω → ℕ} {x : Ω} {K v : ℕ}
    (hK : 0 < K) (hv : 0 < v) (scale : K*v^3 ≤ E.card)
    (hs : z.charge Q x ≤ E.card * (v^2+1)) :
    z.valid x = true := valid_of_short hK hv scale hs

theorem all_caps_of_charge {Q : Ω → ℕ} {x : Ω} {K v : ℕ}
    (hK : 0 < K) (hv : 0 < v) (scale : K*v^3 ≤ E.card)
    (hs : z.charge Q x ≤ E.card * (v^2+1)) :
    ∀ i ∈ E, z.changes i x ≤ z.size i * W^5 ∧ z.patch i x ≤ z.size i / W^4 := by
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one z.large
  have h : ∀ i ∈ E, z.ValidAt i x :=
    of_decide_eq_true (z.valid_of_charge hK hv scale hs)
  intro i hi
  obtain ⟨hc,hp⟩ := h i hi
  exact ⟨hc, (le_div_iff₀ (by positivity : 0 < W^4)).mpr
    (by rw [mul_comm]; exact hp)⟩

/-- Lift a family of real traces to a Run with the unchanged accuracy and
a charge that excludes invalid histories by the trial's time test alone. -/
def toRun {σ : Type} (Q : Ω → ℕ) (correct : Ω → Bool)
    (accurate : (133:ℝ)/200 ≤ μ.avg (fun x => if correct x then 1 else 0))
    (trace : ∀ h, Ω → Traffic.Trace σ E h)
    (length : ∀ h x, (trace h x).slots.card ≤ Q x) : Run Ω σ E where
  μ := μ
  probes := z.charge Q
  correct := correct
  accurate := accurate
  trace := trace
  length h x := (length h x).trans (le_probes _ _ _)

theorem toRun_cost {σ : Type} (Q : Ω → ℕ) (correct : Ω → Bool)
    (accurate : (133:ℝ)/200 ≤ μ.avg (fun x => if correct x then 1 else 0))
    (trace : ∀ h, Ω → Traffic.Trace σ E h)
    (length : ∀ h x, (trace h x).slots.card ≤ Q x) :
    (z.toRun Q correct accurate trace length).cost ≤
      μ.avg (fun x => (Q x : ℝ)) + 3 * (a + ρ * (a+1)) / W :=
  z.charge_bound Q

end Work
end RangeParity.BadCharge

