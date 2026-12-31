module

public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The wave-norm comparison in Step 4

The decomposition in paper line 3988 is an orthogonal decomposition in
the Gibbs L² space. Once the wave pairing is -1, the difference between
the score's squared norm and the inverse wave variance is the squared
norm of the projected score, controlled by the two parts of (S4).
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} {μ : Measure (TorusField N)} {Y F W : TorusField N → ℂ}

private theorem metric_conj_memLp (hY : MemLp Y 2 μ) : MemLp (fun z => conj (Y z)) 2 μ :=
  hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun z => (Complex.norm_conj (Y z)).symm)

private theorem metric_perp_memLp (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    MemLp (perpPart μ Y F) 2 μ := hF.sub (hY.const_mul _)

private theorem metric_perp_add_smul (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hW : MemLp W 2 μ) (a : ℂ) :
    perpPart μ Y (F + a • W) = perpPart μ Y F + a • perpPart μ Y W := by
  have hFY : Integrable (fun z => conj (Y z) * F z) μ := (metric_conj_memLp hY).integrable_mul hF
  have hWY : Integrable (fun z => a * (conj (Y z) * W z)) μ :=
    ((metric_conj_memLp hY).integrable_mul hW).const_mul a
  have hinner : l2Inner μ Y (F + a • W) = l2Inner μ Y F + a * l2Inner μ Y W := by
    unfold l2Inner
    have he (z : TorusField N) : conj (Y z) * (F + a • W) z =
        conj (Y z) * F z + a * (conj (Y z) * W z) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    calc
      _ = ∫ z, conj (Y z) * F z + a * (conj (Y z) * W z) ∂μ :=
        integral_congr_ae (.of_forall he)
      _ = _ := by rw [integral_add hFY hWY, integral_const_mul]
  funext z
  simp only [perpPart, hinner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  ring

private theorem metric_eLpNorm_two_eq {f : TorusField N → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = sqNorm μ f ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, sqNorm]

private theorem metric_eLpNorm_two_le_of_sqNorm_le {f : TorusField N → ℂ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (h : sqNorm μ f ≤ ENNReal.ofReal (C ^ 2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  rw [metric_eLpNorm_two_eq hf, ← Real.sqrt_sq hC, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- A bound on the projected Wick-corrected score and a bound on the projected
Wick cube imply the needed bound on the projected score itself. -/
private theorem metric_projected_score_bound (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hW : MemLp W 2 μ) (a : ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMix : sqNorm μ (perpPart μ Y (F + a • W)) ≤ ENNReal.ofReal (A ^ 2))
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (B ^ 2)) :
    eLpNorm (perpPart μ Y F) 2 μ ≤ ENNReal.ofReal A + ‖a‖ₑ * ENNReal.ofReal B := by
  have hMixLp := metric_perp_memLp hY (hF.add (hW.const_smul a))
  have hWLp := metric_perp_memLp hY hW
  have hmix := metric_eLpNorm_two_le_of_sqNorm_le hMixLp.aestronglyMeasurable hA hMix
  have hwick := metric_eLpNorm_two_le_of_sqNorm_le hWLp.aestronglyMeasurable hB hWick
  have he : perpPart μ Y F = perpPart μ Y (F + a • W) + (-a) • perpPart μ Y W := by
    rw [metric_perp_add_smul hY hF hW, neg_smul]
    abel
  rw [he]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_const_smul, enorm_neg]
  exact add_le_add hmix (mul_le_mul' le_rfl hwick)


private theorem metric_sqNorm_integral {G : TorusField N → ℂ} (hG : MemLp G 2 μ) :
    (sqNorm μ G).toReal = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hG.aestronglyMeasurable.norm.pow 2), sqNorm]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem metric_eLpNorm_sq {G : TorusField N → ℂ} (hG : MemLp G 2 μ) :
    eLpNorm G 2 μ ^ (2 : ℝ) = sqNorm μ G := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hG.aestronglyMeasurable]
  rw [ENNReal.toReal_ofNat, sqNorm]
  simp only [ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The orthogonal decomposition of paper line 3988. -/
public theorem metric_wave_perp_norm (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hpos : 0 < (sqNorm μ Y).toReal) (hpair : l2Inner μ Y F = -1) :
    (sqNorm μ F).toReal = ((sqNorm μ Y).toReal)⁻¹ + (sqNorm μ (perpPart μ Y F)).toReal := by
  let s := (sqNorm μ Y).toReal
  let a := s⁻¹
  have he : perpPart μ Y F = fun x => F x + (a : ℂ) * Y x := by
    funext x
    simp only [perpPart, hpair, neg_div, one_div, neg_mul, sub_neg_eq_add, a, s, Complex.ofReal_inv]
  have hP : MemLp (perpPart μ Y F) 2 μ := by
    rw [he]
    exact hF.add (hY.const_mul (a : ℂ))
  have hiY : Integrable (fun x => ‖Y x‖ ^ 2) μ := by
    simp only [sq]
    exact hY.norm.integrable_mul hY.norm
  have hiF : Integrable (fun x => ‖F x‖ ^ 2) μ := by
    simp only [sq]
    exact hF.norm.integrable_mul hF.norm
  have hc : MemLp (fun x => conj (Y x)) 2 μ :=
    hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (Eventually.of_forall fun x => (Complex.norm_conj (Y x)).symm)
  have hc' : Integrable (fun x => conj (Y x) * F x) μ := hc.integrable_mul hF
  have hPair : (∫ x, (conj (Y x) * F x).re ∂μ) = -1 := by
    have hh := Complex.reCLM.integral_comp_comm hc'
    change (∫ x, (conj (Y x) * F x).re ∂μ) = (l2Inner μ Y F).re at hh
    exact hh.trans (congrArg Complex.re hpair)
  have hx (x : TorusField N) : ‖F x + (a : ℂ) * Y x‖ ^ 2 =
      ‖F x‖ ^ 2 + (2 * a) * (conj (Y x) * F x).re + a ^ 2 * ‖Y x‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [metric_sqNorm_integral hF, metric_sqNorm_integral hP, he]
  change _ = a + _
  simp_rw [hx]
  have hiCross : Integrable (fun x => (2 * a) * (conj (Y x) * F x).re) μ := hc'.re.const_mul _
  have hiSum : Integrable (fun x => ‖F x‖ ^ 2 + (2 * a) * (conj (Y x) * F x).re) μ :=
    hiF.add hiCross
  rw [integral_add hiSum (hiY.const_mul _),
    integral_add hiF hiCross, integral_const_mul, integral_const_mul,
    hPair, ← metric_sqNorm_integral hY]
  change _ = a + (_ + 2 * a * -1 + a ^ 2 * s)
  have hsa : a * s = 1 := inv_mul_cancel₀ hpos.ne'
  linear_combination -a * hsa

/-- The bound on the scalar appearing in the mean Hessian symbol. In the
application, F is the generator of the wave and W is the Wick cube in
(S4). The pairing and the identification with the mean Hessian are the
integration-by-parts identities of paper lines 3987–3989. -/
public theorem metric_wave_symbol_bound (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hW : MemLp W 2 μ) (hpos : 0 < (sqNorm μ Y).toReal) (hpair : l2Inner μ Y F = -1)
    {g ν C : ℝ} (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C) (hν : |ν| ≤ 2) (σ : ℂ)
    (hVar : ‖(((sqNorm μ Y).toReal)⁻¹ : ℂ) - σ‖ ≤ C * g ^ 2)
    (hMix : sqNorm μ (perpPart μ Y (F + ((ν ^ 2 * g : ℝ) : ℂ) • W)) ≤
      ENNReal.ofReal ((C * g ^ 2) ^ 2))
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2)) :
    ‖((sqNorm μ F).toReal : ℂ) - σ‖ ≤ (C + (5 * C) ^ 2) * g ^ 2 := by
  let ξ : ℂ := ((ν ^ 2 * g : ℝ) : ℂ)
  have hξ : ‖ξ‖ ≤ 4 * g := by
    rw [show ‖ξ‖ = ν ^ 2 * g by simp only [ξ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg ν) hg)]]
    refine mul_le_mul_of_nonneg_right ?_ hg
    have h := pow_le_pow_left₀ (abs_nonneg _) hν 2
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have he : ‖ξ‖ₑ = ENNReal.ofReal ‖ξ‖ := (ofReal_norm ξ).symm
  have hLp := metric_projected_score_bound hY hF hW ξ (by positivity : 0 ≤ C * g ^ 2) hC hMix hWick
  rw [he, ← ENNReal.ofReal_mul (norm_nonneg ξ), ← ENNReal.ofReal_add (by positivity) (by positivity)] at hLp
  have hLp' : eLpNorm (perpPart μ Y F) 2 μ ≤ ENNReal.ofReal (5 * C * g) :=
    hLp.trans (ENNReal.ofReal_le_ofReal (by
      nlinarith only [mul_le_mul_of_nonneg_right hξ hC, mul_le_mul_of_nonneg_left hg₂ hC]))
  have hP : MemLp (perpPart μ Y F) 2 μ := hF.sub (hY.const_mul _)
  have hP₂ := ENNReal.rpow_le_rpow hLp' (by norm_num : (0 : ℝ) ≤ 2)
  rw [metric_eLpNorm_sq hP, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)] at hP₂
  have hP' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP₂
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hP'
  rw [metric_wave_perp_norm hY hF hpos hpair, Complex.ofReal_add, Complex.ofReal_inv]
  calc
    _ ≤ ‖(((sqNorm μ Y).toReal)⁻¹ : ℂ) - σ‖ + ‖((sqNorm μ (perpPart μ Y F)).toReal : ℂ)‖ := by
      rw [add_sub_right_comm]
      exact norm_add_le _ _
    _ ≤ C * g ^ 2 + (5 * C * g) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact add_le_add hVar hP'
    _ = _ := by ring

end Phi44.Proofs
