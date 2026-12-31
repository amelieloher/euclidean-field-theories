module

public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus06

/-!
# LiftAll: the plane waves are orthonormal; Bessel's inequality gives square summability

The plane waves `chi`, their inner products and orthonormality are the library's (`Lib.Misc`, the lemmas of M1
`Proofs/F2_1.lean`). `memL2_of_bounded`: the field of the Fourier coefficients
`(2π)^{-4} Re ∫ e^{ik·x} F(k)_i dk` of a bounded measurable `F` on `[-π,π]⁴` is square summable.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow MeasureTheory Complex

/-- One component: `Σ_x |(2π)^{-4} Re ∫ e^{ik·x} f(k) dk|² < ∞` for a bounded measurable `f`. -/
private theorem summable_coeff {f : (Dir → ℝ) → ℂ} (hf : AEStronglyMeasurable f (volume.restrict kbox))
    {M : ℝ} (hM : ∀ᵐ k ∂(volume.restrict kbox), ‖f k‖ ≤ M) :
    Summable fun x : Pt ℤ => (((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k x * f k).re) ^ 2 := by
  have hf' : AEStronglyMeasurable f fourierMeasure := hf.smul_measure _
  have hM' : ∀ᵐ k ∂fourierMeasure, ‖f k‖ ≤ M := Measure.ae_smul_measure hM _
  have hL : MemLp f 2 fourierMeasure := MemLp.of_bound hf' M hM'
  set g : FourierL2 := hL.toLp f
  have hs := Lib.Misc.orthonormal_chi.inner_products_summable g
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) hs
  have h1 : inner ℂ (Lib.Misc.chi x) g = ((2 * Real.pi) ^ 4)⁻¹ • ∫ k in kbox, ewave k x * f k := by
    rw [Lib.Misc.inner_chi, ← Lib.Misc.integral_fm]
    refine integral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with k hk
    rw [hk]
  rw [h1, ← sq_abs]
  have e : ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k x * f k).re =
      (((2 * Real.pi) ^ 4)⁻¹ • ∫ k in kbox, ewave k x * f k).re := by
    rw [Complex.smul_re, smul_eq_mul]
  rw [e]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- **Bessel**: the field `A(x,i) = (2π)^{-4} Re ∫_{[-π,π]⁴} e^{ik·x} F(k)_i dk` of a bounded measurable `F`
is square summable. -/
theorem memL2_of_bounded {F : (Dir → ℝ) → Dir → ℂ}
    (hF : ∀ i, AEStronglyMeasurable (fun k => F k i) (volume.restrict kbox))
    {M : ℝ} (hM : ∀ i, ∀ᵐ k ∂(volume.restrict kbox), ‖F k i‖ ≤ M) :
    Memℓ2 fun e : Link ℤ => ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * F k e.2).re := by
  set a : Pt ℤ → Dir → ℝ := fun x i =>
    (((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k x * F k i).re) ^ 2
  have hs : ∀ i, Summable fun x => a x i := fun i => summable_coeff (hF i) (hM i)
  have hG : Summable fun x => ∑ i, a x i := summable_sum fun i _ => hs i
  have h := Summable.mul_of_nonneg hG (Summable.of_finite (f := fun _ : Dir => (1 : ℝ)))
    (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) (fun _ => zero_le_one)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun e => ?_) h
  simp only [mul_one]
  exact Finset.single_le_sum (f := fun i => a e.1 i) (fun i _ => sq_nonneg _) (Finset.mem_univ e.2)

end YMFlow.M2.Proofs.LiftAll
