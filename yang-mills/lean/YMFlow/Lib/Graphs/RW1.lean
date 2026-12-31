module

public import YMFlow.M1.Defs.Gauge

/-!
# YMFlow.Lib.Graphs.RW1

Library subject `Graphs`: a shared declaration,
copied here unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.LocalMatrix.Geometry` (`treeGauge_root`); its helper `pathProd_zero` of that file is
  an instance of the library's `YMFlow.Lib.Misc.pathProd_zero`, whose one-line proof is inlined here to keep
  the import narrow.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The tree gauge of a cube is `1` at its centre. -/
theorem treeGauge_root (o : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N)) :
    torusTreeGauge o R U o = 1 := by
  unfold torusTreeGauge
  have h0 : (fun i => (o i - o i).valMinAbs) = (0 : Pt ℤ) := by funext i; simp
  simp only [h0]
  rw [if_pos (show InCube 0 R 0 from fun α => by simp)]
  simp [pathProd, segProd_zero]

end YMFlow.Lib.Graphs
