module

public import SigmaModel.Proofs.Del.CompactProfile.Proof
public import SigmaModel.Proofs.Del.InsertionGeometry.Proof
public import SigmaModel.Proofs.Del.InsertionImage.Proof

/-! `DelInsertionImage.Stmt`: the inputs of `DelInsertionImage.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelInsertionImage.Stmt` without open inputs. -/
theorem DelInsertionImage.proof : DelInsertionImage.Stmt :=
  DelInsertionImage.proof_of
    SigmaModel.DelCompactProfileEnergy.proof
    SigmaModel.DelInsertionGeometry.proof

end SigmaModel
