module

public import SigmaModel.Proofs.JoinCont.LinearRounding.Proof
public import SigmaModel.Proofs.JoinCont.RoundLinear.Proof

/-!
# `JoinContRoundLinear` without hypotheses (C4 (3), P2:L4146–4152, L4508–4510)

The only input of `JoinContRoundLinear.proof_of` is `JoinContLinearRounding`, which is proved.
-/

public section

namespace SigmaModel

/-- P2:L4146–4152: the cut linear profiles are deformed into round ones. -/
theorem JoinContRoundLinear.proof : JoinContRoundLinear.Stmt :=
  JoinContRoundLinear.proof_of JoinContLinearRounding.proof

end SigmaModel
