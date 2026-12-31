module

public import SigmaModel.Proofs.Cal.PieceGeometry.Proof
public import SigmaModel.Proofs.Cal.PieceSampler.Proof
public import SigmaModel.Proofs.Cal.SamplingPieces

/-! `CalSamplingPieces.Stmt`: the inputs of `CalSamplingPieces.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalSamplingPieces.Stmt` without open inputs. -/
theorem CalSamplingPieces.proof : CalSamplingPieces.Stmt :=
  CalSamplingPieces.proof_of
    SigmaModel.CalPieceGeometry.proof
    SigmaModel.CalPieceSampler.proof

end SigmaModel
