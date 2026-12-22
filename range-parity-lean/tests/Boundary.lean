import RangeParity

/-! Negative control. The abstract Run interface alone allows any bit to
be declared correct. Consequently there can be no theorem constructing the
certificates from just that interface for large E. -/
noncomputable section
namespace RangeParity.Boundary
open Finset

def emptyTrace (E : Finset ℕ) (h : ℕ) : Traffic.Trace ℕ E h where
  slots := ∅
  changes _ := ∅
  tests _ := ∅
  changes_sub _ _ := Subset.rfl
  tests_sub _ _ := Subset.rfl
  disjoint := fun _ _ _ _ _ => disjoint_empty_left _
  scale i := 128 * (i:ℤ)
  spaced := Traffic.spaced_linear E
  bucket _ := 0
  window := by simp

def freeRun (E : Finset ℕ) : Run Unit ℕ E where
  μ := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  probes _ := 0
  correct _ := true
  accurate := by norm_num [Law.avg]
  trace h _ := emptyTrace E h
  length := by simp [emptyTrace]

theorem no_generic_certificate (E : Finset ℕ) (h : K ≤ E.card) :
    ¬ (freeRun E).HasCertificates 16384 4096 := by
  intro cert
  have hc : (freeRun E).cost = 0 := by simp [Run.cost, Law.avg, freeRun]
  have hb := (freeRun E).five_thirds_of_certificates (by decide) h cert
  rw [hc, mul_zero] at hb
  have hpos : 0 < E.card := lt_of_lt_of_le (by decide : 0 < K) h
  exact (not_lt_of_ge hb) (Real.rpow_pos_of_pos (by positivity) _)

#print axioms no_generic_certificate
end RangeParity.Boundary
