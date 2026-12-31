module

public import Phi44.Proofs.S8b.Exports.WaveGenerator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The wave projection and the inverse wave norm

The orthogonal decomposition after the generator pairing in
Proposition 8.22, paper lines 2629–2632.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs

variable {N : ℕ} {μ : Measure (TorusField N)}

private theorem exports_sqNorm_real {F : TorusField N → ℂ} (hF : MemLp F 2 μ) :
    (sqNorm μ F).toReal = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hF.aestronglyMeasurable.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem exports_sqNorm_finite {F : TorusField N → ℂ} (hF : MemLp F 2 μ) :
    sqNorm μ F ≠ ⊤ := by
  have hf := (hF.integrable_norm_pow (p := 2) (by decide)).lintegral_lt_top
  unfold sqNorm
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, lt_top_iff_ne_top] using hf

/-- If the wave generator pairing is (-1), the projection removes exactly
the inverse squared norm of the wave. -/
public theorem exports_sqNorm_perp {Y A : TorusField N → ℂ} (hY : MemLp Y 2 μ)
    (hA : MemLp A 2 μ) (hpos : 0 < sqNorm μ Y) (hpair : l2Inner μ Y A = -1) :
    ((sqNorm μ Y).toReal)⁻¹ = (sqNorm μ A).toReal - (sqNorm μ (perpPart μ Y A)).toReal := by
  let s := (sqNorm μ Y).toReal
  let a := s⁻¹
  have hs : 0 < s := ENNReal.toReal_pos hpos.ne' (exports_sqNorm_finite hY)
  have he : perpPart μ Y A = fun x => A x + (a : ℂ) * Y x := by
    funext x
    simp only [perpPart, hpair, neg_div, one_div, neg_mul, sub_neg_eq_add, a, s, Complex.ofReal_inv]
  have hP : MemLp (perpPart μ Y A) 2 μ := by
    rw [he]
    exact hA.add (hY.const_mul (a : ℂ))
  have hiY := hY.integrable_norm_pow (p := 2) (by decide)
  have hiA := hA.integrable_norm_pow (p := 2) (by decide)
  have hc : MemLp (fun x => conj (Y x)) 2 μ :=
    hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ fun x => (Complex.norm_conj (Y x)).symm)
  have hc' : Integrable (fun x => conj (Y x) * A x) μ := hc.integrable_mul hA
  have hPair : (∫ x, (conj (Y x) * A x).re ∂μ) = -1 := by
    have hh := Complex.reCLM.integral_comp_comm hc'
    change (∫ x, (conj (Y x) * A x).re ∂μ) = (l2Inner μ Y A).re at hh
    exact hh.trans (congrArg Complex.re hpair)
  have hx (x : TorusField N) : ‖A x + (a : ℂ) * Y x‖ ^ 2 =
      ‖A x‖ ^ 2 + (2 * a) * (conj (Y x) * A x).re + a ^ 2 * ‖Y x‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [exports_sqNorm_real hA, exports_sqNorm_real hP, he]
  change a = _
  simp_rw [hx]
  have hiCross : Integrable (fun x => (2 * a) * (conj (Y x) * A x).re) μ := hc'.re.const_mul _
  have hiSum : Integrable (fun x => ‖A x‖ ^ 2 + (2 * a) * (conj (Y x) * A x).re) μ :=
    hiA.add hiCross
  rw [integral_add hiSum (hiY.const_mul _),
    integral_add hiA hiCross, integral_const_mul, integral_const_mul, hPair, ← exports_sqNorm_real hY]
  change a = _ - (_ + 2 * a * -1 + a ^ 2 * s)
  have hsa : a * s = 1 := inv_mul_cancel₀ hs.ne'
  linear_combination a * hsa

/-- Equation at paper line 2631 for a Gibbs law with integrable score and Hessian. -/
public theorem exports_wave_inverse_norm [NeZero N] {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (hμ : HasGibbsDensity H) (j : TorusSite N)
    (hY : MemLp (wave j) 2 (gibbsLaw H))
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
    (hD : ∀ x y, Integrable (fun φ => hessian H φ x y) (gibbsLaw H)) :
    ((((sqNorm (gibbsLaw H) (wave j)).toReal)⁻¹ : ℝ) : ℂ) =
      (∫ φ, ∑ x, ∑ y, conj (waveCoeff j x) * ((hessian H φ x y : ℂ) * waveCoeff j y)
        ∂gibbsLaw H) -
      ((sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) (generator H (wave j)))).toReal : ℂ) := by
  classical
  have hcS (x : TorusSite N) : MemLp (fun φ => (sitePartial x H φ : ℂ)) 2 (gibbsLaw H) :=
    (hS x).congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable (hS x).aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_real (sitePartial x H φ)).symm)
  have hGen : MemLp (generator H (wave j)) 2 (gibbsLaw H) := by
    rw [show generator H (wave j) = _ from funext (exports_generator_wave H j)]
    exact (memLp_finsetSum _ (fun x _ => (hcS x).mul_const (waveCoeff j x))).neg
  have hp := exports_wave_generator_pair H (hH.differentiable (by simp)) hμ j hY hS
  have hp' : l2Inner (gibbsLaw H) (wave j) (generator H (wave j)) = -1 := by
    unfold l2Inner at hp ⊢
    simp only [Pi.neg_apply, mul_neg, integral_neg] at hp
    linear_combination -hp
  rw [exports_sqNorm_perp hY hGen (exports_sqNorm_wave_pos hμ j) hp', Complex.ofReal_sub,
    exports_sqNorm_generator_wave hH hμ j hS hD]

end Phi44.Proofs
