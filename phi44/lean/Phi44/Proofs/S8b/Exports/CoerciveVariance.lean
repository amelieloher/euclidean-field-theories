module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Proofs.S8b.Exports.Wave
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scalar Brascamp–Lieb bound under a coercive Hessian

This is the Hessian estimate used for the zero mode at paper line 2627.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Brascamp–Lieb with the inverse Hessian estimated by the reciprocal
of a positive lower bound on the Hessian. -/
public theorem exports_brascampLieb_coercive (hBL : BrascampLieb.Stmt)
    {H F : (V → ℝ) → ℝ} {c D : ℝ} (hc : 0 < c) (hH : ContDiff ℝ 2 H)
    (hHess : HessianGE c H) (hF : HasExpGradient F)
    (hgrad : ∀ φ, ∑ x, sitePartial x F φ ^ 2 ≤ D) :
    MemLp F 2 (gibbsLaw H) ∧ variance F (gibbsLaw H) ≤ D / c := by
  let A (φ : V → ℝ) : Matrix V V ℝ := fun x y => sitePartial x (sitePartial y H) φ
  have hform (φ v : V → ℝ) : c * (∑ x, v x ^ 2) ≤ v ⬝ᵥ (A φ *ᵥ v) := by
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, A] using hHess φ v
  have hinv (φ : V → ℝ) : IsUnit (A φ) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w h
    have hz : A φ *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hn := hform φ (v - w)
    rw [hz, dotProduct_zero] at hn
    funext x
    have hs := Finset.single_le_sum (f := fun i : V => (v - w) i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (hs.trans (nonpos_of_mul_nonpos_right hn hc)) (sq_nonneg _)))
  let grad (φ : V → ℝ) (x : V) := sitePartial x F φ
  let z (φ : V → ℝ) := (A φ)⁻¹ *ᵥ grad φ
  have hsol (φ : V → ℝ) : A φ *ᵥ z φ = grad φ := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hinv φ)), Matrix.one_mulVec]
  obtain ⟨hD, hBLF⟩ := hBL V H c hc hH hHess
  obtain ⟨hLp, hInt, hVar⟩ := hBLF F hF z (fun φ x => congrFun (hsol φ) x)
  let : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  refine ⟨hLp, hVar.trans ?_⟩
  have hpair (φ : V → ℝ) : ∑ x, grad φ x * z φ x ≤ D / c := by
    have hz := hform φ (z φ)
    rw [hsol] at hz
    have hz' : c * (∑ x, z φ x ^ 2) ≤ ∑ x, grad φ x * z φ x := by
      simpa only [dotProduct, mul_comm (z φ _) (grad φ _)] using hz
    have hsq : ∑ x, (c * z φ x - grad φ x) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : ∑ x, (c * z φ x - grad φ x) ^ 2 =
        c ^ 2 * (∑ x, z φ x ^ 2) - 2 * c * (∑ x, grad φ x * z φ x) + ∑ x, grad φ x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hid] at hsq
    apply (le_div_iff₀ hc).mpr
    have hscaled := mul_le_mul_of_nonneg_left hz' hc.le
    have hbound := hgrad φ
    change (∑ x, grad φ x ^ 2) ≤ D at hbound
    nlinarith only [hscaled, hsq, hbound]
  calc
    _ ≤ ∫ _ : V → ℝ, D / c ∂gibbsLaw H := integral_mono hInt (integrable_const _) hpair
    _ = _ := by simp

omit [DecidableEq V] in
private theorem exports_linear_mean_zero {H : (V → ℝ) → ℝ}
    (hH : ∀ φ, H (-φ) = H φ) (L : (V → ℝ) →L[ℝ] ℝ) :
    ∫ φ, L φ ∂gibbsLaw H = 0 := by
  let Z := ∫ φ, Real.exp (-H φ)
  let f (φ : V → ℝ) := (Real.exp (-H φ) / Z) • L φ
  have he (φ : V → ℝ) : f (-φ) = -f φ := by
    simp only [f, hH, map_neg, smul_neg]
  have hi := integral_neg_eq_self f (volume : Measure (V → ℝ))
  change (∫ φ, f (-φ)) = ∫ φ, f φ at hi
  simp_rw [he, integral_neg] at hi
  rw [gibbsLaw, integral_tilted]
  change (∫ φ, f φ) = 0
  linarith only [hi]

private theorem exports_linear_second_moment (hBL : BrascampLieb.Stmt)
    {H : (V → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (hH : ContDiff ℝ 2 H)
    (hHess : HessianGE c H) (hEven : ∀ φ, H (-φ) = H φ) (L : (V → ℝ) →L[ℝ] ℝ) :
    MemLp L 2 (gibbsLaw H) ∧ (∫ φ, (L φ) ^ 2 ∂gibbsLaw H) ≤
      (∑ x, (L (Pi.single x 1)) ^ 2) / c := by
  have hL : HasExpGradient L := by
    refine ⟨L.differentiable, ‖L‖, 0, fun φ => ?_⟩
    simp only [L.fderiv, zero_mul, Real.exp_zero, mul_one, le_rfl]
  obtain ⟨hLp, hVar⟩ := exports_brascampLieb_coercive hBL (D := ∑ x, (L (Pi.single x 1)) ^ 2)
    hc hH hHess hL (by intro φ; simp only [sitePartial, L.fderiv, le_rfl])
  rw [variance_eq_integral L.continuous.measurable.aemeasurable, exports_linear_mean_zero hEven,
    show (fun φ => (L φ - 0) ^ 2) = (fun φ => (L φ) ^ 2) by simp only [sub_zero]] at hVar
  exact ⟨hLp, hVar⟩

open scoped ENNReal in
/-- The uniform wave bound from a positive Hessian and an even potential.
It applies in particular to the terminal wave in paper line 2627. -/
public theorem exports_wave_coercive_bound (hBL : BrascampLieb.Stmt) {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} {c : ℝ} (hc : 0 < c) (hH : ContDiff ℝ 2 H)
    (hHess : HessianGE c H) (hEven : ∀ φ, H (-φ) = H φ) (j : TorusSite N) :
    sqNorm (gibbsLaw H) (wave j) ≤ ENNReal.ofReal c⁻¹ := by
  classical
  let L : TorusField N →L[ℝ] ℂ := ∑ x, waveCoeff j x • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
  have he (φ : TorusField N) : L φ = wave j φ := by
    simp only [L, wave, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply]
  have hC (x : TorusSite N) : L (Pi.single x 1) = waveCoeff j x := by
    rw [he]
    simp [wave, Pi.single_apply, apply_ite Complex.ofReal]
  let R := Complex.reCLM.comp L
  let I := Complex.imCLM.comp L
  obtain ⟨hR, hRbound⟩ := exports_linear_second_moment hBL hc hH hHess hEven R
  obtain ⟨hI, hIbound⟩ := exports_linear_second_moment hBL hc hH hHess hEven I
  have hiR := hR.integrable_norm_pow (p := 2) (by decide)
  have hiI := hI.integrable_norm_pow (p := 2) (by decide)
  simp only [Real.norm_eq_abs, sq_abs] at hiR hiI
  have hf (φ : TorusField N) : ‖wave j φ‖ₑ ^ 2 = ENNReal.ofReal ((R φ) ^ 2 + (I φ) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← he]
    simp only [R, I, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, pow_two]
  have hCoeff : ∑ x, ((R (Pi.single x 1)) ^ 2 + (I (Pi.single x 1)) ^ 2) = 1 := by
    obtain ⟨hd, _⟩ := hBL (TorusSite N) H c hc hH hHess
    let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
    have hh := exports_sqNormField_wave (μ := gibbsLaw H) j
    simp only [sqNormField, classicalGrad, exports_partialAt_wave, lintegral_const, measure_univ, mul_one] at hh
    have hh' := congrArg ENNReal.toReal hh
    have hn (x : TorusSite N) : (R (Pi.single x 1)) ^ 2 + (I (Pi.single x 1)) ^ 2 = ‖waveCoeff j x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [R, I, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, hC,
        Complex.normSq_apply, pow_two]
    have he' : (∑ x : TorusSite N, ‖waveCoeff j x‖ₑ ^ 2) =
        ENNReal.ofReal (∑ x : TorusSite N, ‖waveCoeff j x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simpa only [hn, he', ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.toReal_one] using hh'
  unfold sqNorm
  simp_rw [hf]
  have hInt : Integrable (fun φ => R φ ^ 2 + I φ ^ 2) (gibbsLaw H) := hiR.add hiI
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => by positivity),
    integral_add hiR hiI]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (∑ x, (R (Pi.single x 1)) ^ 2) / c + (∑ x, (I (Pi.single x 1)) ^ 2) / c :=
      add_le_add hRbound hIbound
    _ = _ := by rw [← add_div, ← Finset.sum_add_distrib, hCoeff, one_div]

end Phi44.Proofs
