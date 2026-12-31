module

public import SigmaModel.Statements.Cal.Reference
import SigmaModel.Proofs.Cal.SamplingIncrements.Proof
import SigmaModel.Proofs.Cal.SamplingLaw.Proof

/-!
# `CalSamplingIncrements.Stmt`

l.cal.sampling, the energy bounds (P2:L4586–4592, L4606): the input of
`CalSamplingIncrements.proof_of` is `CalSamplingLaw.proof`.
-/

public section

namespace SigmaModel

/-- `CalSamplingIncrements.Stmt` without open inputs. -/
theorem CalSamplingIncrements.proof : CalSamplingIncrements.Stmt :=
  CalSamplingIncrements.proof_of CalSamplingLaw.proof

end SigmaModel
