module

public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import YMFlow.Lib.Laplace.Laplace01

public section

namespace YMFlow.M1.Weak

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Weak.Stmt N ε K := by
  intro N ε K F m hm
  have hk : 0 < _root_.YMFlow.kappa N * Real.log K.b := by
    have h3 : (1 : ℝ) < K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 < K.b)
    exact mul_pos (Lib.Laplace.kappa_pos N K.two_le_N) (Real.log_pos h3)
  have h := abs_le.mp (F.rough m hm)
  have e1 := K.ε_pos
  have e2 := K.ε_le
  have h4 : ε * (_root_.YMFlow.kappa N * Real.log K.b) ≤ _root_.YMFlow.kappa N * Real.log K.b := by
    nlinarith
  constructor <;> nlinarith [h.1, h.2, mul_pos e1 hk]

end YMFlow.M1.Weak
