module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Main.TheoremF
public import SigmaModel.Proofs.Point.Axial.Closed.PointRelativePlane
public import SigmaModel.Proofs.Point.Early.Closed.PointEarly
public import SigmaModel.Proofs.Point.Heat.Closed.PointHeat
public import SigmaModel.Proofs.Point.Quadratic.DiagonalShort
public import SigmaModel.Proofs.Point.Susceptibility.Closed.PointSusceptibility
public import SigmaModel.Proofs.Point.Time.Integral

/-! `TheoremF.Stmt`: the inputs of `TheoremF.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremF.Stmt` without open inputs. -/
theorem TheoremF.proof : TheoremF.Stmt :=
  TheoremF.proof_of
    SigmaModel.PointHeat.proof
    SigmaModel.PointEarly.proof
    SigmaModel.PointDiagonalShort.proof
    SigmaModel.Bg.TorusPaths.proof
    SigmaModel.PointRelativePlane.proof
    SigmaModel.PointSusceptibility.proof
    SigmaModel.PointTimeIntegral.proof

end SigmaModel
