module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapRareHalving
public import SigmaModel.Proofs.Gap.RatioPolynomial.Main

/-! `GapRatioPolynomial.Stmt`: the inputs of `GapRatioPolynomial.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRatioPolynomial.Stmt` without open inputs. -/
theorem GapRatioPolynomial.proof : GapRatioPolynomial.Stmt :=
  GapRatioPolynomial.proof_of
    SigmaModel.GapRareHalving.proof

end SigmaModel
