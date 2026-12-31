module

public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Gap.ResamplePair.Proof
public import SigmaModel.Proofs.Gap.VertexGeometry.OutputInterior

/-! `GapResamplePair.Stmt`: the inputs of `GapResamplePair.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapResamplePair.Stmt` without open inputs. -/
theorem GapResamplePair.proof : GapResamplePair.Stmt :=
  GapResamplePair.proof_of
    SigmaModel.CalSamplingLaw.proof
    SigmaModel.GapOutputInterior.proof

end SigmaModel
