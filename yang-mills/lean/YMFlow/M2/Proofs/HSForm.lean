module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.HSForm.Closed
public import YMFlow.M2.Proofs.HSForm.PartD
public import YMFlow.M2.Proofs.HSForm.Inv
public import YMFlow.M2.Proofs.HSForm.Dense
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.Haar.PB1
import YMFlow.Lib.Haar.PB2

/-!
# x.hsform (02:106-127): the energy of the Helffer–Sjöstrand operator

The seven parts are proved in the helper files: (a) `closed_part` (`Closed`), (b) `dense_part`
(`Dense`, `DenseK`), (c) `coercive_part` (`PartC`), (d) `hodge_part` (`PartD`, `Hodge`), (e)
`inverse_part` (`Inv`, `Lin`, `Hil`), (f) `bochner_part` (`PartF`, `Bochner`, `BochnerInt`), (g)
`smooth_part` (`Closed`).
-/

public section

namespace YMFlow.M2.Proofs.HSForm

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.HSForm.Stmt N := fun N =>
  ⟨Lib.Haar.closed_part N, dense_part N, Lib.Haar.coercive_part N, hodge_part N, inverse_part N, Lib.Haar.bochner_part N,
    smooth_part N⟩

end YMFlow.M2.Proofs.HSForm
