module

public import SigmaModel.Proofs.Drift.FoldedJets.FiniteRealization
public import SigmaModel.Statements.Drift.FormalJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Output energy coefficients for DriftFormalFoldedJets, L1934 and L2221.
The same finite Taylor realization also applies to the coarse kinetic energy.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput
open scoped Matrix

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] {n : ℕ}
    (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

def energyPath (y : Y) (g : ℝ) : ℝ :=
  (1 / 2 : ℝ) • ∑' r, I.bondWeight y r •
    inner ℝ (pathDual I φ r g) (pathDual I φ r g)

theorem energy_path_taylor
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) (y : Y) :
    TaylorRealization φ 7 (energyPath I φ y) (I.energyAt y) := by
  have h (r : RowOf Y) := pathDual_taylor I φ (finite_stencils I) he ht r
  exact (TaylorRealization.kernel_tsum (I.bondWeight y) (Set.toFinite _) _ _
    (fun r => (h r).dot (h r) he ht)).smul (1 / 2)

end

end SigmaModel.DriftFoldedJets
