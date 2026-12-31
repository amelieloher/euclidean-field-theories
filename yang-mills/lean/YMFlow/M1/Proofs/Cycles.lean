module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03

public section

namespace YMFlow.M1.Cycles

open YMFlow

variable {M : Type} [AddCommGroup M]

/-! ## The sweep in the direction `s` -/

variable {A : Field ℤ M} {a b : Pt ℤ} {s k : Dir}

theorem proof : ∀ (N : ℕ), _root_.YMFlow.Cycles.Stmt N :=
  fun N => ⟨Lib.Graphs.cycles_for ℝ, Lib.Graphs.cycles_for (Lie N)⟩

end YMFlow.M1.Cycles
