module

public import SigmaModel.Proofs.Field.Reverse.Generator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp

/-!
# Moment to norm conversion for `FieldReverse`

The even scalar moment and the nonnegative energy moment give the norm
estimate in L8089–L8090, including the zero time increment.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldReverse

private theorem eLpNorm_even {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (m : ℕ) (hm : 1 ≤ m) (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) ν) :
    eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) ν =
      ENNReal.ofReal ((∫ x, f x ^ (2 * m) ∂ν) ^ (↑(2 * m : ℕ) : ℝ)⁻¹) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast (show 2 * m ≠ 0 by omega))
    (ENNReal.natCast_ne_top (2 * m))]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs]
  have he (x : ℝ) : |x| ^ (2 * m) = x ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
  simp only [he]

private theorem eLpNorm_positive {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a : X → ℝ} (m : ℕ) (hm : 1 ≤ m) (ha : MemLp a (m : ℝ≥0∞) ν) (ha0 : ∀ x, 0 ≤ a x) :
    eLpNorm a (m : ℝ≥0∞) ν =
      ENNReal.ofReal ((∫ x, a x ^ m ∂ν) ^ (m : ℝ)⁻¹) := by
  rw [ha.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast (show m ≠ 0 by omega)) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (ha0 _)]

/-- Taking the even root exhibits the square root of the time and energy. -/
theorem norm_of_even_moment {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {ν : Measure Y} {f : X → ℝ} {a : Y → ℝ}
    (m : ℕ) (hm : 1 ≤ m) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) P) (ha : MemLp a (m : ℝ≥0∞) ν)
    (ha0 : ∀ x, 0 ≤ a x)
    (h : (∫ x, f x ^ (2 * m) ∂P) ≤ B * d ^ m * (∫ x, a x ^ m ∂ν)) :
    eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (B ^ (↑(2 * m : ℕ) : ℝ)⁻¹ * Real.sqrt d) *
        (eLpNorm a (m : ℝ≥0∞) ν) ^ (1 / 2 : ℝ) := by
  let A := ∫ x, a x ^ m ∂ν
  let p : ℝ := (↑(2 * m : ℕ) : ℝ)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hA : 0 ≤ A := integral_nonneg fun x => pow_nonneg (ha0 x) _
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmp : (m : ℝ) * p = 1 / 2 := by dsimp [p]; push_cast; field_simp
  have hpm : (m : ℝ)⁻¹ * (1 / 2) = p := by dsimp [p]; push_cast; field_simp
  rw [eLpNorm_even m hm hf, eLpNorm_positive m hm ha ha0]
  calc
    _ ≤ ENNReal.ofReal ((B * d ^ m * A) ^ p) := ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (integral_nonneg fun x => (even_two_mul m).pow_nonneg _) h hp)
    _ = _ := by
      change ENNReal.ofReal ((B * d ^ m * A) ^ p) =
        ENNReal.ofReal (B ^ p * Real.sqrt d) * ENNReal.ofReal (A ^ (m : ℝ)⁻¹) ^ (1 / 2 : ℝ)
      rw [Real.mul_rpow (by positivity : 0 ≤ B * d ^ m) hA,
        Real.mul_rpow hB (pow_nonneg hd _), ← Real.rpow_natCast d m,
        ← Real.rpow_mul hd, hmp, ← Real.sqrt_eq_rpow,
        ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ p * Real.sqrt d),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) (by norm_num),
        ← Real.rpow_mul hA, hpm]

end SigmaModel.FieldReverse
