import RangeParity.FirstMask
import RangeParity.SecondMask
import RangeParity.FiveThirds

/-!
# Lower bound with explicit mask witnesses

This form does not assume an error estimate for either mask. To use it,
supply the coupling, the fixed-message exposure data and the exact expansion
for each row and query tuple. The construction from a cell-probe program is
not part of this theorem.
-/
noncomputable section
namespace RangeParity.Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

def HasCertificates (R C : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 4*R*(C+1)*v^3 ≤ E.card → ∀ i ∈ E,
    ∃ k : ℕ, 16 ≤ k ∧ ∃ b : Experiment k,
      Nonempty (FirstMask.Coupling b ((z.trials (v^2)).mass i) (v^2)) ∧
      ∀ s : Finset (Fin k), ¬ Selector.small Finset.univ s →
        ∃ p : Presentation b.X b.Batch k E.card R, ∀ x qs,
          Nonempty (SecondMask.Expansion k v (b.ideal s x qs) (p.estimate (C*v^3) x qs))

theorem of_certificates {R C : ℕ} (cert : z.HasCertificates R C) : z.Simulates R C := by
  intro v hv h i hi
  obtain ⟨k, hk, b, ⟨z₁⟩, rest⟩ := cert v hv h i hi
  refine ⟨k, hk, b, z₁.preserve, ?_⟩
  intro s hs
  obtain ⟨p, he⟩ := rest s hs
  refine ⟨p, fun x q => ?_⟩
  obtain ⟨z₂⟩ := he x q
  exact z₂.error hk hv

theorem five_thirds_of_certificates {R C : ℕ}
    (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card) (cert : z.HasCertificates R C) :
    (E.card:ℝ) ^ (5/3:ℝ) ≤ 200 * ((4*R*(C+1):ℕ):ℝ) * z.cost :=
  z.five_thirds hR hD (z.of_certificates cert)

end RangeParity.Run
