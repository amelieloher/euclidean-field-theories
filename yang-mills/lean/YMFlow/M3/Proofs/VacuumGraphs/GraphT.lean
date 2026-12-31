module

public import YMFlow.M3.Proofs.VacuumGraphs.GraphSum
public import YMFlow.Paper.Defs.AppBGraph2

/-!
# `graphSumT` at `h = 2` as Gaussian moments of the vertices

`graphSumT … 2` is `absGraphSum` for the vertices `vertexT` and the lines `lineT` on the fine torus.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {TT : Type}

theorem graphSumT_eq_abs (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N) {Lc Lf : ℕ+}
    (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N)) (tg : GaugeTarget (Torus Lf) N TT)
    (G : GaugeKernels (Torus Lf) N TT) :
    graphSumT K W0 W1 W2 H V U tg G 2 le_rfl =
      absGraphSum (fun κ d is => vertexT K W0 W1 W2 H V U tg G κ (d := d) is) (lineT K W0 V U tg G) := rfl

end YMFlow.M3.Proofs.VacuumGraphs
