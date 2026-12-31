module

public import SigmaModel.Statements.Mass.Assembly
public import SigmaModel.Proofs.Mass.Pairing.Lower
public import SigmaModel.Proofs.Mass.Pairing.Compare
public import SigmaModel.Proofs.Mass.AngleMoments.Proof

/-! MassAngles, t.mass.angles, L6288–L6295 and L6342–L6380. -/

public section

namespace SigmaModel

theorem MassAngles.proof_of (hdirections : MassLocalDirection.Stmt)
    (hcost : MassLocalCost.Stmt) (htrial : MassAngleTrial.Stmt)
    (hpair : FormCalc.MassPairing.Stmt) (hcomplex : Bg.FormComplexify.Stmt) :
    MassAngles.Stmt :=
  massAngles_assembly hdirections hcost MassAngleMoments.proof htrial
    (MassAnglePairingLower.proof_of hcomplex) hpair MassAnglePairingCompare.proof

end SigmaModel
