module

public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.SUChart.SUChart01

public section

noncomputable section

namespace YMFlow.M1.Commutant

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem proof : ∀ (N : ℕ), _root_.YMFlow.Commutant.Stmt N := by
  intro N
  exact ⟨Lib.Misc.real_scalar, Lib.Misc.invariant_bilinear, Lib.Misc.invariant_zero, Lib.Misc.invariant_functional⟩

end YMFlow.M1.Commutant
