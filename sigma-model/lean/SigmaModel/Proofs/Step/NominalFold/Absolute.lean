module

public import SigmaModel.Proofs.Step.NominalFold.Regularity
public import SigmaModel.Proofs.Step.FoldTerm.Proof

/-! Absolute nominal folding on tested graphs (L1885–L1893, L2114). -/

public section

namespace SigmaModel

theorem NominalFoldAbsolute.proof : NominalFoldAbsolute.Stmt :=
  nominalFoldAbsolute NominalRegularity.proof FoldTermBound.proof NominalFold.largeStepInput

end SigmaModel
