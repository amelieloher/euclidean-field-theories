module

public import SigmaModel.Statements.Reflection.Assembly
public import SigmaModel.Proofs.Reflection.Limits.Symmetry
public import SigmaModel.Proofs.Reflection.Moments.Spin
public import SigmaModel.Proofs.Reflection.Rayleigh.Extension
public import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower
public import SigmaModel.Proofs.Reflection.Neighbour.Correlation

/-!
# The unrestricted plane edge (L6606–L6616)

The spin moments, Rayleigh bounds and positive neighbour correlation assemble
the spin and unrestricted transfer masses at every positive inverse temperature.
-/

public section

namespace SigmaModel

theorem PlaneEdgeAll.proof : PlaneEdgeAll.Stmt :=
  planeEdgeAll_assembly DyadicPlaneSpinSymmetry.proof PlaneSpinMoments.proof
    PlaneRayleighExtension.proof PlaneSpinRayleighLower.proof PlaneNeighbourCorrelation.proof

end SigmaModel
