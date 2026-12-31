module

public import SigmaModel.Statements.Mass.Assembly
public import SigmaModel.Proofs.Mass.Witness.Witness
public import SigmaModel.Proofs.Mass.PlaneLower.Lower
public import SigmaModel.Proofs.Mass.PlaneLower.Slab
public import SigmaModel.Proofs.Mass.PlaneSlab.Proof
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Reflection.Limits.Convergence
public import SigmaModel.Proofs.Reflection.Limits.Symmetry

/-! MassPlane, L6584–L6634, via the assembly of the mass estimates. -/

public section

namespace SigmaModel

theorem MassPlane.proof_of (hmasses : PlaneMasses.Stmt) (hdecay : ScreenDecay.Stmt)
    (hangles : MassAngles.Stmt) : MassPlane.Stmt :=
  massPlane_assembly hmasses MassPlaneLower.proof MassPlaneSlab.proof
    MassPlaneAngleWitness.proof hdecay MassPlaneLocalSlab.proof
    DyadicPlaneSpatialSymmetry.proof DyadicPlaneSpinSymmetry.proof hangles
    MobNormalizer.proof DyadicFullWeakLimit.proof

end SigmaModel
