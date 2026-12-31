module

public import SigmaModel.Proofs.Cal.OutputSupport
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof

/-! `CalOutputSupport.Stmt`: the inputs of `CalOutputSupport.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalOutputSupport.Stmt` without open inputs. -/
theorem CalOutputSupport.proof : CalOutputSupport.Stmt :=
  CalOutputSupport.proof_of
    SigmaModel.CalSamplingLaw.proof

end SigmaModel
