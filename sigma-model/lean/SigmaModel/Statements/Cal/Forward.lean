module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Entropy.Windows

/-!
# l.tilt.forward, P2:L4610–4649
The simulation kernels consume the retained microscopic spins only. Each
simulated window has its original marginal under the microscopic law.
Conditional independence is imposed on disjoint retained neighbourhoods.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

def Cal.retained (s : Schedule) (hs : s.Valid) (ref : Bool)
    (D : Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
      (s.sideAt ref (Fin.last s.J)/s.mesh))) (radius : ℕ) :
    Finset (s.LevelSite ref 0) :=
  letI := s.levelNeZero hs ref (Fin.last s.J)
  descendants s hs ref 0 (Fin.last s.J)
    (Compact.neighbourhood (incidentSet (R := s.sideAt ref (Fin.last s.J))
      (K := s.mesh) D) radius)

/-- A common coupling of any finite family of terminal requests.
P2:L4644–4649. Correct marginal means equality after integrating the
microscopic law, and disjoint neighbourhoods give independent simulations
given that field. The neighbourhoods allow wrapping and empty requests. -/
def CalForwardLocal.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ (ref : Bool) (E : Reference D ref), E.Valid r →
    ∀ m : ℕ, ∀ (A : Fin m → Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
        (s.sideAt ref (Fin.last s.J)/s.mesh))) (t : ℝ), 1 ≤ t →
    let X := fun a => A a → Vertex s.n
    let B := fun a => retained s hs ref (A a) ⌈C*t⌉₊
    ∃ (κ : ∀ a : Fin m, Kernel (Level s ref 0) (X a))
      (K : Kernel (Level s ref 0) (∀ a, X a))
      (μ : Measure (Run s ref × (∀ a, X a))),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = E.P ∧
      μ.map (fun z => (z.1.q,z.2)) = (E.P.map Run.q) ⊗ₘ K ∧
      (∀ a q, (K.map fun z => z a) q = κ a q) ∧
      (∀ a q q', Set.EqOn q q' (B a) → κ a q = κ a q') ∧
      (∀ I : Finset (Fin m), (∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (B a) (B b)) →
        ∀ q, (K.map fun z (a : I) => z a.val) q =
          Measure.pi (fun a : I => κ a.val q)) ∧
      ∀ a, μ.map (fun z => z.2 a) = E.P.map (fun z x => z.ω x.val) ∧
        μ.real {z | (fun x : A a => z.1.ω x.val) ≠ z.2 a} ≤
          C * (A a).card * Real.exp (-c*t)

end
end SigmaModel
