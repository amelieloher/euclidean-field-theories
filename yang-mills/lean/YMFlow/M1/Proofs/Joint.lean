module

public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Haar.Haar01

public section

namespace YMFlow.M1.Joint

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Joint.Stmt N ε K := by
  intro N ε K
  refine ⟨Lib.Haar.noiseDensity N, fun F => ⟨fun j h => ⟨Lib.Misc.indep_chainLaw F j h, F.measurable_chainU j h,
    F.chainLaw_map_chainU j h, Lib.Misc.given F j h⟩, fun m hm1 => Lib.Misc.step F m hm1⟩⟩

end YMFlow.M1.Joint
