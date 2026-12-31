module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Interpolation of the second and sixth moments, P2:L6403. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.BondAverage

/-- The fourth moment is bounded by the product of the L² norm and
the cube of the L⁶ norm, by Hölder. -/
theorem eLpNorm_four_pow_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ (4 : ℕ) ≤ eLpNorm f 2 μ * eLpNorm f 6 μ ^ (3 : ℕ) := by
  have h4 := eLpNorm_norm_rpow (p := 1) f hf (by norm_num : (0 : ℝ) < 4)
  have h3 := eLpNorm_norm_rpow (p := 2) f hf (by norm_num : (0 : ℝ) < 3)
  norm_num [ENNReal.rpow_natCast, Real.rpow_natCast] at h4 h3
  rw [← h4, ← h3, ← eLpNorm_norm f hf]
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
    (μ := μ) (f := fun x => ‖f x‖) (g := fun x => ‖f x‖ ^ (3 : ℕ))
    (fun a b : ℝ => a * b) 1 (by fun_prop) hf.norm
    (hf.norm.pow 3)
    (Filter.Eventually.of_forall fun x => by rw [norm_mul]; simp)
  have he : (fun x => ‖f x‖ ^ (4 : ℕ)) = fun x => ‖f x‖ * ‖f x‖ ^ (3 : ℕ) := by
    funext x
    ring
  rw [he]
  simpa only [ENNReal.coe_one, one_mul] using hh

end SigmaModel.BondAverage
