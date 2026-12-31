module

public import SigmaModel.Statements.Grad.ChainWeightsAssembly
public import SigmaModel.Proofs.Grad.PairCancellation
public import SigmaModel.Proofs.Pred.ReferenceForm.Reference
public import SigmaModel.Proofs.Pred.Prediction.Closed.CutGridPrediction
public import SigmaModel.Proofs.Pred.FinitePrecision.EqualGrid

/-!
# l.grad.weights on both grids of the actual chain (P2:L3216–3298)
The assembly with the proved prediction statements of Section 4 discharged. It remains
conditional on the grid comparison of Section 6 and on three statements of Section 7.
-/

@[expose] public section

open SigmaModel.Grad

namespace SigmaModel

noncomputable section

/-- l.grad.weights for the actual chain, from the statements which it uses. -/
theorem GradChainWeights.proof_of (gpc : GridPredictionComparison.Stmt)
    (rwt : GradReferenceWeights.Stmt) (iwt : GradIrregularWeights.Stmt)
    (rs : GradReferenceSigma.Stmt) : GradChainWeights.Stmt :=
  gradChainWeights_of CutReferenceForm.proof CutGridPrediction.proof gpc CutEqualGrid.proof
    rwt iwt GradDiagonalCorrection.proof rs

end
end SigmaModel
