module

public import SigmaModel.Proofs.Drift.FoldedJets.PhysicalCost
public import SigmaModel.Proofs.Drift.FoldedJets.ParentMatrixOrder
public import SigmaModel.Proofs.Drift.FoldedJets.NumeratorCoefficients

/-!
# The finite Step numerator is the exact conditional perturbation with
the retained precision and determinant terms, L1914–1922 and L2225–2229.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput DriftFinite
open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)
    (κ : Lattice → ℝ)

def truncatedParentPhase (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  let A := Matrix.of I.ops.cov * radialMatrix I v g
  scaledCoarse I v g - commonCost I v κ g (parentRead I v g w) +
    (affineSquare I v g w - affineSquare I v g (scaledMean I v g))/2 -
    (normalApprox I v g w - normalApprox I v g (scaledMean I v g))/2 -
    (∑ x, areaLog (g^2*‖w x‖^2))/2 +
    (A.trace-(A^2).trace/2)/2

variable (Z : X → Amb (d+1)) (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4)

local notation "φ" => legValue (pole d) (fun y => liftTail (v y)) Z

include hg in
theorem parent_numerator_read (w : X → Amb (d+1))
    (hw : ∀ x, pathChart I φ x g = g • w x)
    (hsmall : ∀ x, g^2*‖w x‖^2 ≤ 1/4)
    (hcost : (∑ r, ‖finePhysical I φ g r‖^2)/2 + (∑ y, oldPath I φ y g) =
      g^2 * commonCost I v κ g (parentRead I v g w)) :
    (∑ y, numeratorPath I φ y g) = g^2 * truncatedParentPhase I v κ g w := by
  have hphys := physical_energy_split I φ g
  have hE := energy_total I φ g
  rw [scaled_energy_read I v Z g hg] at hE
  have ha := scaled_affine_read I v Z g hg w hw
  have hr := scaled_residual_read I v Z g hg
  have harea := scaled_area_read I v Z g w hw hsmall
  have ht := path_tangent_read I v Z g hg (pathChart I φ) w hw
  have hm := path_tangent_read I v Z g hg (pathMean I φ) (scaledMean I v g)
    (path_mean_scaled I v Z g hg)
  have htrace := path_trace_read I v Z g hg
  rw [numerator_total, harea, htrace]
  simp only [Finset.sum_sub_distrib, ht, hm, smul_eq_mul]
  unfold pathSquares
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, real_inner_self_eq_norm_sq]
  rw [ha,hr]
  unfold truncatedParentPhase
  dsimp only
  rw [Finset.sum_add_distrib] at hphys
  ring_nf at hphys hE hcost ⊢
  linarith

end

end SigmaModel.DriftFoldedJets
