module

public import SigmaModel.Statements.Join.Assembly
public import SigmaModel.Proofs.Join.Lattice.RingOrRelease
public import SigmaModel.Proofs.Join.Lattice.ConstantBoundary
public import SigmaModel.Proofs.Join.PathCalculus.CrudePath
public import SigmaModel.Proofs.Join.PathCalculus.AnnulusTransfer

/-!
# JoinLattice, L4 (P2:L4088–4089, L4158–4160, L4370–4372, L4530).
Apply the checked release-budget assembly to the two local path constructions.
-/

public section

namespace SigmaModel

theorem JoinLattice.proof : JoinLattice.Stmt :=
  joinLattice_of_localPaths JoinPathCalculus.proof JoinBoxGeometry.proof
    JoinCrudePath.proof JoinAnnulusTransfer.proof
    JoinRingOrRelease.proof JoinConstantBoundary.proof

end SigmaModel
