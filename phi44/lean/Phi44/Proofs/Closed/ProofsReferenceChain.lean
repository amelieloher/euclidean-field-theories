module

public import Phi44.Statements.Foundations.S7.ReferenceChain
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# `Phi44.Proofs.referenceChain`

The conditional proof `Phi44.Proofs.referenceChain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceChain.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.referenceChain : Phi44.ReferenceChain.Stmt :=
  Phi44.Proofs.referenceChain_of
    Phi44.Proofs.referenceMatricesPosDef
    Phi44.Proofs.blockAvgMulTranspose

end
