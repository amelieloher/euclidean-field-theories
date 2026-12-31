module

public import SigmaModel.Statements.Spin.Assembly
public import SigmaModel.Proofs.Spin.Auxiliary.Potential
public import SigmaModel.Proofs.Spin.Grouped.Proof
public import SigmaModel.Proofs.Spin.Output.Closed.SpinOutputRegular
public import SigmaModel.Proofs.Spin.Contraction.Closed.SpinCentredContraction
public import SigmaModel.Proofs.Spin.ErrorFields.ErrorFields
public import SigmaModel.Proofs.Spin.Source.Proof

/-!
# SpinLocalPrediction, SpinContraction and SpinErrors
L3305–L3317, L3419–L3432 and L3556–L3567.
The independent parts give the corresponding conjunctions.
-/

public section

namespace SigmaModel

theorem SpinLocalPrediction.proof_of (hTransfer : SpinDivergenceTransfer.Stmt) :
    SpinLocalPrediction.Stmt :=
  ⟨SpinAuxPotentialBound.proof, hTransfer, SpinOutputRegular.proof⟩

theorem SpinContraction.proof : SpinContraction.Stmt :=
  ⟨SpinCentredContraction.proof, SpinContractionSource.proof⟩

theorem SpinErrors.proof_of (hDiv : SpinDivergenceTransfer.Stmt) : SpinErrors.Stmt :=
  ⟨SpinErrorFields.proof_of hDiv, SpinGroupedErrors.proof⟩

end SigmaModel
