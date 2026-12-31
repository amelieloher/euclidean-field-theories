module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Powers of log β are eventually below β

Collected from the proofs named
in each part below, text unchanged except for the names of the declarations it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

/-! From `YMFlow.M2.Proofs.HSEquation.Thresh`. -/

section HSEquationThresh

open Filter

/-- A constant times a power of `log β` is at most `β` for large `β`. -/
theorem ev_logpow_le (Kc b : ℝ) : ∀ᶠ β : ℝ in atTop, Kc * Real.log β ^ b ≤ β := by
  have hc : 0 < 1 / (|Kc| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop b one_pos).def hc, eventually_ge_atTop 0] with β hβ h0
  rw [Real.rpow_one, Real.norm_of_nonneg h0] at hβ
  calc Kc * Real.log β ^ b ≤ |Kc| * ‖Real.log β ^ b‖ := by
        rw [Real.norm_eq_abs, ← abs_mul]; exact le_abs_self _
    _ ≤ |Kc| * (1 / (|Kc| + 1) * β) := mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
    _ = |Kc| / (|Kc| + 1) * β := by ring
    _ ≤ 1 * β := by
        refine mul_le_mul_of_nonneg_right ?_ h0
        rw [div_le_one (by positivity)]; linarith
    _ = β := one_mul β

end HSEquationThresh

end YMFlow.Lib.Misc
