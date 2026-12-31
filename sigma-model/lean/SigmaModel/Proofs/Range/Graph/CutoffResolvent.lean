module

public import SigmaModel.Proofs.Range.Gap.BoundedGenerator

/-!
# Weak resolvent on a spectral cutoff (P2:L6485–6489)

The inverse multiplier and its spectral first moment are bounded on the cutoff.
The unit form resolvent therefore puts the inverse in the generator domain.
-/

public section

open scoped NNReal

namespace SigmaModel.Bg.HeatCalculus

open Spectrum

private theorem cutoff_inverse_isSymbol {g v : ℝ} (hgv : 0 < g + v) :
    IsSymbol (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) := by
  have hmeas : MeasurableSet {r : ℝ≥0 | g ≤ (r : ℝ)} :=
    measurableSet_le measurable_const NNReal.continuous_coe.measurable
  refine ⟨Measurable.ite hmeas (by fun_prop) measurable_const, (g + v)⁻¹, ?_⟩
  intro r
  by_cases hr : g ≤ (r : ℝ)
  · have hrv : 0 < (r : ℝ) + v := by linarith
    dsimp only
    rw [ite_eq_left hr, ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hrv.le)]
    exact (inv_le_inv₀ hrv hgv).2 (by linarith)
  · simpa [hr] using (inv_nonneg.mpr hgv.le)

private theorem cutoff_first_moment {g v : ℝ} (hgv : 0 < g + v) (r : ℝ≥0) :
    let m : ℂ := if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0
    (r : ℂ) * m = (1 - (if (r : ℝ) < g then 1 else 0)) - (v : ℂ) * m := by
  dsimp only
  by_cases hr : g ≤ (r : ℝ)
  · have hrv : (r : ℂ) + (v : ℂ) ≠ 0 := by
      exact_mod_cast (show (r : ℝ) + v ≠ 0 by linarith)
    rw [ite_eq_left hr, ite_eq_right (not_lt.mpr hr), sub_zero]
    apply eq_sub_of_add_eq
    rw [← add_mul, mul_inv_cancel₀ hrv]
  · simp [hr, lt_of_not_ge hr]

/-- The cutoff resolvent solves the weak shifted equation on data supported in `[g,∞)`. -/
theorem cutoff_resolvent_generator {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsFormCalculus G P) {g v : ℝ} (hgv : 0 < g + v)
    {f : E} (hf : P (fun r => if (r : ℝ) < g then 1 else 0) f = 0) :
    let m : ℝ≥0 → ℂ := fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0
    IsGenerator G (P m f) (f - (v : ℂ) • P m f) := by
  let m : ℝ≥0 → ℂ := fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0
  let low : ℝ≥0 → ℂ := fun r => if (r : ℝ) < g then 1 else 0
  have hm : IsSymbol m := cutoff_inverse_isSymbol hgv
  have hlow : IsSymbol low := by
    refine ⟨Measurable.ite (measurableSet_lt NNReal.continuous_coe.measurable
      measurable_const) measurable_const measurable_const, 1, ?_⟩
    intro r
    by_cases hr : (r : ℝ) < g <;> simp [low, hr]
  have hmom : (fun r : ℝ≥0 => (r : ℂ) * m r) = fun r => (1 - low r) - (v : ℂ) * m r :=
    funext (cutoff_first_moment hgv)
  have hhigh := symbolSub (symbolConst 1) hlow
  have hvm := symbolMul (symbolConst (v : ℂ)) hm
  have hgen := generator_of_bounded_symbol hP hm (by rw [hmom]; exact symbolSub hhigh hvm) f
  have hshift : P (fun r => (r : ℂ) * m r) f = f - (v : ℂ) • P m f := by
    rw [hmom, calculusSub hP.calculus hhigh hvm,
      calculusSub hP.calculus (symbolConst 1) hlow, hP.calculus.one, hP.calculus.smul _ _ hm]
    simp [hf, low]
  simpa only [hshift] using hgen

end SigmaModel.Bg.HeatCalculus
