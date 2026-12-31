module

public import SigmaModel.Statements.Range.Assembly

/-! t.range from t.gap and the statements of Section 12, P2:L310–331. -/

public section

namespace SigmaModel

theorem TheoremRange.proof_of
    (gapThm : TheoremGap.Stmt)
    (closable : ModelClosable.Stmt)
    (plane : PlaneGibbs.Stmt)
    (torus : Bg.TorusDisintegration.Stmt)
    (calculus : ModelHeatCalculus.Stmt.{0})
    (gapSupport : RelaxGapSupport.Stmt)
    (existsInv : RelaxInverseExists.Stmt)
    (scalar : RelaxScalarPairing.Stmt)
    (orbit : RelaxHeatOrbit.Stmt)
    (specEnergy : RelaxSpectralEnergy.Stmt)
    (dissipation : RangeDissipation.Stmt.{0})
    (offSupport : RelaxModelOffSupport.Stmt)
    (weight : RelaxHeatWeight.Stmt)
    (cross : RelaxHeatCross.Stmt)
    (component : RelaxHeatComponent.Stmt)
    (heatInv : RelaxHeatInverse.Stmt)
    (sep : RelaxRadiusSeparation.Stmt)
    (scale : RelaxRangeScale.Stmt)
    (empty : RelaxEmptySupport.Stmt)
    (small : RelaxSmallShiftTests.Stmt)
    (bonds : RelaxBondTests.Stmt)
    (pass : RelaxPlaneTests.Stmt)
    (mask : RelaxTestMask.Stmt) :
    TheoremRange.Stmt :=
  assembleRelaxRange
    gapThm closable plane torus calculus gapSupport existsInv scalar orbit specEnergy
    dissipation offSupport weight cross component heatInv sep scale empty small bonds pass
    mask

end SigmaModel
