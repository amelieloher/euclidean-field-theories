module

public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Proofs.Vertices.TorusNorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Torus.Torus12
import YMFlow.Lib.Torus.Torus14

/-!
# x.vertices

The seeds `Y_{j,d}` on `ℤ⁴` and on a torus: degree and parity (`PartDeg`), convergence of the seed sums (`PartConv`),
the norm bound on `ℤ⁴` (`PartNorm`) and on the torus (`PartTorusNorm`), the Taylor coefficients on the torus
(`PartTorus`), the periodisation (`PartPer`) and the domain and `Y_0` (`PartTorus0`).
-/

public section

namespace YMFlow.M2.Proofs.Vertices

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.DerivNorm.Stmt N) →
    _root_.YMFlow.M2.Vertices.Stmt N ε K :=
  fun _ _ K hD => ⟨Lib.Gaussian.partDeg K, Lib.Taylor.partConv K, Lib.Torus.partNorm K, Lib.Torus.partTorus hD K, partTorusNorm K, Lib.Torus.partPer K, Lib.Torus.partTorus0 hD K⟩

end YMFlow.M2.Proofs.Vertices
