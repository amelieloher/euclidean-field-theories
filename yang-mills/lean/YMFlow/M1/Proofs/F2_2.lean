module

public import YMFlow.M1.Statements.Facts
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus02

public section

namespace YMFlow.M1.F2_2

theorem proof : _root_.YMFlow.Facts.Holo.CauchyStmt ∧ _root_.YMFlow.Facts.Holo.LimitStmt ∧
    _root_.YMFlow.Facts.Holo.ShiftStmt :=
  ⟨Lib.Misc.cauchyProof, Lib.Misc.limitProof, Lib.Torus.shiftProof⟩

end YMFlow.M1.F2_2
