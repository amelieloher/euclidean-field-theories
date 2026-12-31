module

public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Aliases
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.PSeries
import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Torus.Torus02

/-!
# Periodicity of symbols in the momentum (copied from M1 `Lift/Per`, `Symbols/ConjKernel`)
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-- `ℓ_j k_z = k + 2πz`. -/
theorem smul_fineMom {b : ℕ} (hb : Odd b) (j : ℕ) (z : Pt ℤ) (k : Dir → ℝ) :
    ((b : ℝ) ^ j) • fineMom b j k z = Lib.Torus.shiftK k z := by
  have : ((b : ℝ) ^ j) = ((b ^ j : ℕ) : ℝ) := by push_cast; rfl
  rw [this, Lib.Haar.fineMom_eq, Lib.Haar.smul_fm _ (by exact_mod_cast hb.pow.pos.ne') z k]
  rfl

end YMFlow.M2.Proofs.ScalingAll
