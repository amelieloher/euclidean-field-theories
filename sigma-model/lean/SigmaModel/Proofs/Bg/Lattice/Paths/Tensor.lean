module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Abel

/-!
# TorusPathTensor

Double telescoping along coordinate paths at L4532–L4537.

-/

public section

namespace SigmaModel.Bg

theorem TorusPathTensor.proof : TorusPathTensor.Stmt := by
  intro t w o y z E _ F
  rw [Finset.sum_comm]
  simp_rw [PathGeometry.sum_pathIncrement _ o y]
  rw [Finset.sum_sub_distrib, PathGeometry.sum_pathIncrement, PathGeometry.sum_pathIncrement]
  abel

end SigmaModel.Bg
