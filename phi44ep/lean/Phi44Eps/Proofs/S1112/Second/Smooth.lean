module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# The density of `Q_r * ν`

Paper `paper/phi44eps.tex`, line 4508 (Step 4 of the proof of Proposition 12.4): if `|ν̂(q)| ≤ B|q|²`, then `Q_r * ν` has a density of at most `C α d_r B r⁻⁵`. Here this is the bound of the integral of
`ψ ∈ C_c(ℝ³)` against `Q_r * ν`, by Fubini's theorem and the Fourier inversion of the heat kernel.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs.SecondOrder

open CovFlow FreeField

/-- `∫ e^{-r²|q|²} |q|² dq ≤ C r⁻⁵`, with the integrability. -/
private theorem gauss_moment {r : ℝ} (hr : 0 < r) (q : Space) : Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * ‖q‖ ^ 2 ≤ 2 / r ^ 2 * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) := by
  have h1 : Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) = Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : r ^ 2 / 2 * ‖q‖ ^ 2 * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (r ^ 2 / 2 * ‖q‖ ^ 2)]
  have h3 : ‖q‖ ^ 2 = 2 / r ^ 2 * (r ^ 2 / 2 * ‖q‖ ^ 2) := by field_simp
  calc Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * ‖q‖ ^ 2
      = 2 / r ^ 2 * (r ^ 2 / 2 * ‖q‖ ^ 2 * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2))) * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) := by
        rw [h1]; nth_rw 3 [h3]; ring
    _ ≤ 2 / r ^ 2 * 1 * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The number `(2π)⁻³ · 2 (2π)^{3/2}`, which bounds `(2π)⁻³ ∫ e^{-|q|²} |q|² dq`. -/
@[expose] noncomputable def smoothConst : ℝ := (2 * Real.pi)⁻¹ ^ 3 * (2 * (2 * Real.pi) ^ (3 / 2 : ℝ))

theorem smoothConst_nonneg : 0 ≤ smoothConst := by
  have := Real.pi_pos
  unfold smoothConst
  positivity

/-- `∫ᵛ k(z - y) dν(y)` for the heat kernel `k`, if `|ν̂(q)| ≤ B|q|²`. -/
private theorem abs_heat_conv_le {ν : SignedMeasure Space} (hν : SineFree ν) {r B : ℝ} (hr : 0 < r) (hB : ∀ q, |signedFourier ν q| ≤ B * ‖q‖ ^ 2) (z : Space) :
    |∫ᵛ y, heat (r ^ 2) (z - y) ∂•ν| ≤ smoothConst * B * r ^ (-5 : ℝ) := by
  have := finite_variation ν
  have hp := Real.pi_pos
  have hr2 : 0 < r ^ 2 := by positivity
  have hB0 : 0 ≤ B := by
    obtain ⟨q, hq⟩ := exists_ne (0 : Space)
    have h1 := (abs_nonneg _).trans (hB q)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  set c : ℝ := (2 * Real.pi)⁻¹ ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hi : Integrable (fun p : Space × Space => c * Real.exp (-(r ^ 2 * ‖p.2‖ ^ 2)) * Real.cos ⟪p.2, z - p.1⟫) (ν.variation.prod volume) :=
    (((integrable_gauss hr2).const_mul c).comp_snd ν.variation).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  have e1 : ∫ᵛ y, heat (r ^ 2) (z - y) ∂•ν = ∫ q : Space, c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * (Real.cos ⟪q, z⟫ * signedFourier ν q) := by
    have h1 (y : Space) : heat (r ^ 2) (z - y) = ∫ q : Space, c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * Real.cos ⟪q, z - y⟫ := by
      rw [heat_eq hr2, ← integral_const_mul]
      simp only [hc, mul_assoc]
    simp only [h1]
    rw [vintegral_integral_swap ν volume (f := fun y q => c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * Real.cos ⟪q, z - y⟫) hi]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have e1 := VectorMeasure.integral_fun_smul (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) (c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2))) fun y => Real.cos ⟪q, z - y⟫
    simp only [smul_eq_mul] at e1
    have e2 := integral_cos_add hν q (-⟪q, z⟫)
    have e3 (y : Space) : Real.cos (-⟪q, z⟫ + ⟪q, y⟫) = Real.cos ⟪q, z - y⟫ := by
      rw [← Real.cos_neg, inner_sub_right]
      ring_nf
    simp only [e3, Real.cos_neg] at e2
    simp only [e1, e2]
  have hr2' : 0 < r ^ 2 / 2 := by positivity
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_gauss hr2').const_mul (c * B * (2 / r ^ 2))) (.of_forall fun q => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |Real.cos ⟪q, z⟫| * |signedFourier ν q| ≤ 1 * (B * ‖q‖ ^ 2) := mul_le_mul (Real.abs_cos_le_one _) (hB q) (abs_nonneg _) zero_le_one
    calc c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * (|Real.cos ⟪q, z⟫| * |signedFourier ν q|) ≤ c * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * (1 * (B * ‖q‖ ^ 2)) := by gcongr
      _ = c * B * (Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * ‖q‖ ^ 2) := by ring
      _ ≤ c * B * (2 / r ^ 2 * Real.exp (-(r ^ 2 / 2 * ‖q‖ ^ 2))) := mul_le_mul_of_nonneg_left (gauss_moment hr q) (by positivity)
      _ = _ := by ring
  · have h1 := integral_gauss_cos hr2' (0 : Space)
    simp only [inner_zero_right, Real.cos_zero, mul_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero] at h1
    have h2 : (Real.pi / (r ^ 2 / 2)) ^ (3 / 2 : ℝ) = (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ (-3 : ℝ) := by
      rw [show Real.pi / (r ^ 2 / 2) = 2 * Real.pi * r ^ (-2 : ℝ) by rw [Real.rpow_neg hr.le, Real.rpow_two]; field_simp, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
      norm_num
    have h3 : r ^ (-5 : ℝ) = r ^ (-3 : ℝ) * (r ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      norm_num
    rw [integral_const_mul, h1, h2, h3, smoothConst]
    ring

/-- The integral of `ψ ∈ C_c(ℝ³)` against `Q_r * ν`, if `|ν̂(q)| ≤ B|q|²`. -/
theorem abs_vintegral_kernel_conv_le {ε r B : ℝ} (hd : 0 ≤ alphaExp ε * cutMass ε r) (hr : 0 < r) {ν : SignedMeasure Space} (hν : SineFree ν)
    (hB : ∀ q, |signedFourier ν q| ≤ B * ‖q‖ ^ 2) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    |∫ᵛ x, ψ x ∂•signedConv (signedDiff (cutDensityMeasure ε r) 0) ν| ≤ (∫ x, |ψ x|) * (alphaExp ε * cutMass ε r * (smoothConst * B * r ^ (-5 : ℝ))) := by
  have := finite_variation ν
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨M, hM0, hM⟩ := isCc_bounded hψ
  have hψi : Integrable ψ := hψ.1.integrable_of_hasCompactSupport hψ.2
  set d : ℝ := alphaExp ε * cutMass ε r with hdd
  have e (x : Space) : cutDensity ε r x = d * heat (r ^ 2) x := rfl
  have h0 (x : Space) : 0 ≤ cutDensity ε r x := mul_nonneg hd (heat_nonneg hr2.le x)
  have hQi : Integrable (cutDensity ε r) := (integrable_heat hr2).const_mul _
  have hQc : Continuous (cutDensity ε r) := (continuous_heat _).const_mul d
  have hfin : IsFiniteMeasure (cutDensityMeasure ε r) := isFiniteMeasure_withDensity_ofReal hQi.2
  have hint (f : Space → ℝ) : ∫ x, f x ∂cutDensityMeasure ε r = ∫ x, cutDensity ε r x * f x := by
    rw [cutDensityMeasure, integral_withDensity_eq_integral_toReal_smul₀ hQi.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  have hF : Continuous fun x => ∫ᵛ y, ψ (x + y) ∂•ν :=
    VectorMeasure.continuous_of_dominated (bound := fun _ => M) (fun x => (hψ.1.comp (by fun_prop)).aestronglyMeasurable) (fun x => .of_forall fun y => hM _)
      (integrable_const _) (.of_forall fun y => hψ.1.comp (by fun_prop))
  have hFi : Integrable (fun x => ∫ᵛ y, ψ (x + y) ∂•ν) (cutDensityMeasure ε r) :=
    .of_bound hF.aestronglyMeasurable (M * tv ν) (.of_forall fun x => abs_vintegral_le ν hM0.le fun y => hM _)
  have hsm (c : ℝ) (f : Space → ℝ) : ∫ᵛ y, c * f y ∂•ν = c * ∫ᵛ y, f y ∂•ν := by
    simpa only [smul_eq_mul] using VectorMeasure.integral_fun_smul (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) c f
  have i1 : Integrable (fun p : Space × Space => cutDensity ε r p.2 * ψ (p.2 + p.1)) (ν.variation.prod volume) :=
    (hQi.comp_snd ν.variation).mul_bdd (c := M) (hψ.1.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => hM _)
  have i2 : Integrable (fun p : Space × Space => ψ p.2 * cutDensity ε r (p.2 - p.1)) (ν.variation.prod volume) := by
    refine (hψi.comp_snd ν.variation).mul_bdd (c := d * (r ^ 2) ^ (-(3 / 2 : ℝ))) (hQc.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (h0 _), e]
    exact mul_le_mul_of_nonneg_left (heat_le_rpow hr2 _) hd
  have key : ∫ᵛ x, ψ x ∂•signedConv (signedDiff (cutDensityMeasure ε r) 0) ν = ∫ z, ψ z * (d * ∫ᵛ y, heat (r ^ 2) (z - y) ∂•ν) := by
    rw [vintegral_conv _ ν hψ.1 hM, KernelNorm.integral_signedDiff _ _ hFi (integrable_zero_measure), integral_zero_measure, sub_zero, hint]
    simp only [← hsm]
    rw [← vintegral_integral_swap ν volume (f := fun y x => cutDensity ε r x * ψ (x + y)) i1]
    have h1 (y : Space) : ∫ x, cutDensity ε r x * ψ (x + y) = ∫ z, ψ z * cutDensity ε r (z - y) := by
      rw [← integral_sub_right_eq_self (fun x => cutDensity ε r x * ψ (x + y)) y]
      simp only [sub_add_cancel, mul_comm]
    simp only [h1]
    rw [vintegral_integral_swap ν volume (f := fun y z => ψ z * cutDensity ε r (z - y)) i2]
    simp only [e]
  rw [key, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψi.abs.mul_const _) (.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hd, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_heat_conv_le hν hr hB z) hd) (abs_nonneg _)

end Phi44Eps.Proofs.SecondOrder
