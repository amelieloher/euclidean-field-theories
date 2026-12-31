module

public import SigmaModel.Statements.FormCalc.TwoLabels
import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffInput

/-!
# CutoffFamily

The finite-family localisation bound of L4827–L4834 and L5920–L5923, including
the normalized-family estimate of L5671–L5674. The proof is already available
in the Cost part, via its single-cutoff graph identity and deficit cutoff.
-/

public section

namespace SigmaModel

theorem FormCalc.CutoffFamily.proof : FormCalc.CutoffFamily.Stmt :=
  CostExteriorTwo.cutoffFamily_input

end SigmaModel
