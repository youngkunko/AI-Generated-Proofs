import RangeParity.Dynamic

/-! # The coordinates actually passed to the machine -/
noncomputable section
namespace RangeParity
open Execution Geometry

/-- Concatenate exactly the lists passed to the insertion loops. -/
def Execution.Stream.prefix (s : Stream) (r : ℕ) : List Point :=
  (List.range r).flatMap s.points

theorem Execution.Stream.prefix_eq (s : Stream) (r : ℕ) :
    s.prefix r = RankCompression.stream s.B s.ℓ s.schedule (s.deposits r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [s.stream_succ r, ← ih]
    simp [Stream.prefix, List.range_succ]

namespace Online.Params
variable (p : Params)

def LegalStream (n : ℕ) : Prop :=
  ∀ (X : p.Table) (q : p.Ask),
    let s := MQ.plain p X
    let allPoints := s.prefix (2*p.N)
    allPoints.Nodup ∧ allPoints.length = 2*p.N*(4*p.L) ∧
    (∀ a ∈ allPoints, InGrid n a) ∧ InGrid n (p.ask q) ∧
    ∀ t : p.Mark, p.truth X t q =
      dominanceParity (p.ask q) (s.prefix (p.focal t+1))

theorem legalStream {n : ℕ} (fit : 32*(p.L+1)*p.N+1 ≤ n) : p.LegalStream n := by
  intro X q s ps
  obtain ⟨h1,h2,h3,h4,h5⟩ := p.legal fit X q
  dsimp only [ps]
  rw [s.prefix_eq]
  refine ⟨h1,h2,h3,h4,?_⟩
  intro t
  rw [s.prefix_eq, show s.deposits (p.focal t+1) = p.deposits X t from h5 t]
  rfl

/-- The raw code is converted to a grid point before the query tree is selected. -/
theorem request_input {A V : ℕ} (M : p.Algorithm A V) (X : p.Table) (i : ℕ)
    (reg : Fin (2^p.W)) (q : p.Ask) :
    M.request (MQ.plain p X) i reg (p.raw q) = M.query i reg (p.ask q) := rfl

end Online.Params
end RangeParity
