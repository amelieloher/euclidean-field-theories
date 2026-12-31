module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.Local
public import SigmaModel.Proofs.Bg.Polymer.Mayer.MayerUrsell
public import SigmaModel.Proofs.Bg.Polymer.Tree.GraphExpansion
public import SigmaModel.Proofs.Bg.Polymer.Tree.GreedyTree
public import SigmaModel.Proofs.Bg.Polymer.Tree.Joining

/-!
# b.mayer-ursell, without hypotheses

The expansion of the logarithm (L1680–L1684, L1712, L1739) and its local form (L1703–L1738), with the graph
expansion, the tree bound and the joining sum supplied by their proofs.
-/

public section

namespace SigmaModel.Bg

theorem MayerUrsell.proof : MayerUrsell.Stmt :=
  MayerUrsell.proof_of UrsellGraphExpansion.proof UrsellTree.proof TreeJoining.proof

theorem MayerLocal.proof : MayerLocal.Stmt :=
  MayerLocal.proof_of UrsellTree.proof TreeJoining.proof

end SigmaModel.Bg
