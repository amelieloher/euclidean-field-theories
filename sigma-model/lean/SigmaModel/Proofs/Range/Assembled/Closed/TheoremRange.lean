module

public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Gap.Assembled.Closed.TheoremGap
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Model.Closable.PlaneGibbs
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Point.Dissipation.Dissipation
public import SigmaModel.Proofs.Range.Assembled.TheoremRange
public import SigmaModel.Proofs.Range.Bonds.Tests
public import SigmaModel.Proofs.Range.Gap.Support
public import SigmaModel.Proofs.Range.Graph.InverseExists
public import SigmaModel.Proofs.Range.Graph.ScalarPairing
public import SigmaModel.Proofs.Range.Orbit.HeatOrbit
public import SigmaModel.Proofs.Range.Orbit.SpectralEnergy
public import SigmaModel.Proofs.Range.PlaneTests.PlaneTests
public import SigmaModel.Proofs.Range.Tail.Inverse
public import SigmaModel.Proofs.Range.Tests.Mask
public import SigmaModel.Proofs.Range.Tests.SmallShift
public import SigmaModel.Proofs.Range.Upper.EmptySupport
public import SigmaModel.Proofs.Range.Upper.Radius
public import SigmaModel.Proofs.Range.Upper.Scale
public import SigmaModel.Proofs.Range.Weight.HeatComponent
public import SigmaModel.Proofs.Range.Weight.HeatCross
public import SigmaModel.Proofs.Range.Weight.HeatWeight
public import SigmaModel.Proofs.Range.Weight.ModelOffSupport

/-! `TheoremRange.Stmt`: the inputs of `TheoremRange.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremRange.Stmt` without open inputs. -/
theorem TheoremRange.proof : TheoremRange.Stmt :=
  TheoremRange.proof_of
    SigmaModel.TheoremGap.proof
    SigmaModel.ModelClosable.proof
    SigmaModel.PlaneGibbs.proof
    SigmaModel.Bg.TorusDisintegration.proof
    SigmaModel.ModelHeatCalculus.proof
    SigmaModel.RelaxGapSupport.proof
    SigmaModel.RelaxInverseExists.proof
    SigmaModel.RelaxScalarPairing.proof
    SigmaModel.RelaxHeatOrbit.proof
    SigmaModel.RelaxSpectralEnergy.proof
    SigmaModel.RangeDissipation.proof
    SigmaModel.RelaxModelOffSupport.proof
    SigmaModel.RelaxHeatWeight.proof
    SigmaModel.RelaxHeatCross.proof
    SigmaModel.RelaxHeatComponent.proof
    SigmaModel.RelaxHeatInverse.proof
    SigmaModel.RelaxRadiusSeparation.proof
    SigmaModel.RelaxRangeScale.proof
    SigmaModel.RelaxEmptySupport.proof
    SigmaModel.RelaxSmallShiftTests.proof
    SigmaModel.RelaxBondTests.proof
    SigmaModel.RelaxPlaneTests.proof
    SigmaModel.RelaxTestMask.proof

end SigmaModel
