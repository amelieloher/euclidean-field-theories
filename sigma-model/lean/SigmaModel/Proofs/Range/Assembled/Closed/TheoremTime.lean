module

public import SigmaModel.Proofs.Gap.Assembled.Closed.TheoremGap
public import SigmaModel.Proofs.Main.Closed.TheoremF
public import SigmaModel.Proofs.Range.Assembled.TheoremTime
public import SigmaModel.Proofs.Range.Time.Decay
public import SigmaModel.Proofs.Range.Time.Integral

/-! `TheoremTime.Stmt`: the inputs of `TheoremTime.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremTime.Stmt` without open inputs. -/
theorem TheoremTime.proof : TheoremTime.Stmt :=
  TheoremTime.proof_of
    SigmaModel.TheoremGap.proof
    SigmaModel.TheoremF.proof
    SigmaModel.RelaxHarmonicDecay.proof
    SigmaModel.RelaxTimeIntegral.proof

end SigmaModel
