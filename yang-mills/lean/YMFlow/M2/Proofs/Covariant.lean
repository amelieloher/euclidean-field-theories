module

public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic.Module
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.Paper.Defs.S11Calc
public import YMFlow.Lib.Misc.Misc05
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Lib.Series.Series05
public import YMFlow.M1.Defs.Aliases
public import Mathlib.Analysis.Convex.Topology
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Matrix.Spectrum
public import YMFlow.Lib.Misc.Misc24
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YMFlow.Lib.Misc.Misc25
import YMFlow.Lib.Misc.Misc31
import YMFlow.Lib.Misc.Misc32

/-!
# l.covariant (Lemma 11.3)

`Part0`-`Part2` (the algebra, symbols and traces), `Part3` (`f(𝒪)`, its covariance, multiplicativity, the
spectrum and the derivative of `trLog`), `Part4` (`jfrak`), `Part5` (block sums, scaling, unitary conjugation)
and `PartDom` (the domains).
-/

public section

namespace YMFlow.M2.Proofs.Covariant

theorem proof : _root_.YMFlow.M2.Covariant.Stmt :=
  ⟨Lib.Misc.part0, Lib.Misc.part1, Lib.Misc.part2, Lib.Misc.part3, Lib.Misc.part4, Lib.Misc.part5, Lib.Misc.partDom⟩

end YMFlow.M2.Proofs.Covariant
