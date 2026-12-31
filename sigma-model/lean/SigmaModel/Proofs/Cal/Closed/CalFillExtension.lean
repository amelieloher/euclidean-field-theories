module

public import SigmaModel.Proofs.Cal.FillContinuous.Main
public import SigmaModel.Proofs.Cal.FillExtension

/-! `CalFillExtension.Stmt`: the inputs of `CalFillExtension.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalFillExtension.Stmt` without open inputs. -/
theorem CalFillExtension.proof : CalFillExtension.Stmt :=
  CalFillExtension.proof_of
    SigmaModel.CalFillContinuous.proof

end SigmaModel
