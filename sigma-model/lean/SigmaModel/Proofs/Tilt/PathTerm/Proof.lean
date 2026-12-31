module

public import SigmaModel.Proofs.Tilt.PathTerm.Main
public import SigmaModel.Proofs.Tilt.MarginChain.Proof
public import SigmaModel.Proofs.Tilt.DescentRuns.Main

/-!
# Proof of `TiltPathTerm` (P2:L5719–5733)

The bound of one family of translated paths. `TiltMarginChain`, `TiltDescentRuns` and
`TiltFiniteGlue` are proved; the gains (`TiltPathGain`), the failures (`TiltFailRuns`) and the
recorded reference run (`TiltRecordedReference`) are hypotheses.
-/

public section

namespace SigmaModel

/-- `TiltPathTerm` (P2:L5719–5733) from the gains, the failures and the recorded reference. -/
theorem TiltPathTerm.proof_of (hGain : TiltPathGain.Stmt) (hFail : TiltFailRuns.Stmt)
    (hRec : TiltRecordedReference.Stmt) : TiltPathTerm.Stmt :=
  TiltPathTerm.of_suppliers TiltMarginChain.proof hGain hFail hRec TiltDescentRuns.proof

end SigmaModel
