module

public import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Abel

/-! Distances of the projected bonds used by the kinetic convolution (L2890, L3012). -/

public section

namespace SigmaModel.LocFar

open ObsLoads

private theorem latticeAdd (x y : Site 0 0) : toLattice (x + y) = toLattice x + toLattice y := by
  funext j
  fin_cases j <;> rfl

private theorem latticeStep (j : Fin 2) : toLattice (step 0 0 j) = unitStep j := by
  funext i
  fin_cases j <;> fin_cases i <;> rfl

theorem latticeOnPlane (x : Lattice) : toLattice (toPlane x) = x := by
  funext j
  fin_cases j <;> rfl

private theorem planeDistance (x y : Site 0 0) :
    siteDist x y = stepNorm (toLattice x - toLattice y) := by
  rfl

theorem projectedDistance {G : Type} [AddCommGroup G] (T : Periods G)
    (a b : Site 0 0) :
    T.graphDist (T.proj (toLattice a)) (T.proj (toLattice b)) ≤ siteDist b a := by
  rw [planeDistance]
  exact graphDist_le T (map_sub T.proj _ _)

theorem projectedTipDistance {G : Type} [AddCommGroup G] (T : Periods G)
    (a : Site 0 0) (f : Bond 0) :
    T.graphDist (T.proj (toLattice a)) (T.proj (toLattice f.tip)) ≤ siteDist f.1 a + 1 := by
  apply (projectedDistance T a f.tip).trans
  rw [planeDistance, planeDistance f.1 a, Bond.tip, latticeAdd, latticeStep]
  rw [show toLattice f.1 + unitStep f.2 - toLattice a =
    toLattice f.1 - toLattice a + unitStep f.2 by abel]
  exact (stepNorm_add_le _ _).trans_eq (by rw [stepNorm_unit])

end SigmaModel.LocFar
