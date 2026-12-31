module

public import SigmaModel.Proofs.Bg.Paths.Bessel.SchwartzSeries
public import SigmaModel.Proofs.Bg.Paths.Bessel.Torus

/-!
# Compatibility of localization and periodization

The Fourier expansion of the localized test gives the product of cutoffs
in the nested-square argument at L8308–L8313.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace SigmaModel.Bg.Bessel

private theorem cutoff_support (ψ g : 𝓢(Amb 2, ℂ)) :
    tsupport (SchwartzMap.smulLeftCLM ℂ (fun x => ψ x) g) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx => subset_closure ?_) isClosed_closure
  change ψ x ≠ 0
  intro hψ
  apply hx
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, hψ, zero_smul]

private theorem mode_pairing_bound (a : Amb 2) {L : ℝ} (hL : 0 < L)
    (f : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport f)
    (hf : tsupport f ⊆ fourierSquareInterior a L) :
    ∀ p : ℕ, ∃ C : ℝ, ∀ k : Mode, (1 + ‖frequency L k‖) ^ p *
      ‖UnitAddTorus.mFourierCoeff (periodicTest a hL f hf) k‖ ≤ C := by
  intro p
  obtain ⟨C, _, hC⟩ := schwartz_decay (𝓕 f) (p : ℝ)
  refine ⟨(L ^ 2)⁻¹ * C, fun k => ?_⟩
  rw [periodicTest_coeff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have he : (∫ x, squareMode a L (-k) x * f x) = 𝓕 (cutoffSquareMode a L (-k) f hc) 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, cutoffMode_apply]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm (squareMode a L (-k) x) (f x)
  rw [he, fourier_cutoffMode, norm_mul, norm_squareMode, one_mul, frequency_neg, zero_sub,
    neg_neg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_natCast] using hC (frequency L k))
    (by positivity)

private theorem summable_coeff {L : ℝ} (hL : 0 < L) (c : Mode → ℂ)
    (h : ∃ C : ℝ, ∀ k, (1 + ‖frequency L k‖) ^ (4 : ℕ) * ‖c k‖ ≤ C) :
    Summable c := by
  obtain ⟨C, hC⟩ := h
  refine Summable.of_norm ((summable_decay_frequency L hL).mul_left C |>.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun k => ?_)
  have hp : (1 + ‖frequency L k‖) ^ (4 : ℝ) = (1 + ‖frequency L k‖) ^ (4 : ℕ) :=
    Real.rpow_natCast _ 4
  rw [decay, Real.rpow_neg (by positivity), hp, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le (hC k)

private theorem cutoff_periodic_series (a : Amb 2) {L : ℝ} (hL : 0 < L)
    (χ f : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) (hc' : HasCompactSupport f)
    (hχ : tsupport χ ⊆ fourierSquareInterior a L)
    (hf : tsupport f ⊆ fourierSquareInterior a L) :
    HasSum (fun k : Mode => UnitAddTorus.mFourierCoeff (periodicTest a hL f hf) k •
      cutoffSquareMode a L k χ hc) (SchwartzMap.smulLeftCLM ℂ (fun x => χ x) f) := by
  let c := UnitAddTorus.mFourierCoeff (periodicTest a hL f hf)
  have hdec := mode_pairing_bound a hL f hc' hf
  have hsum := summable_coeff hL c (hdec 4)
  obtain ⟨G, hG⟩ := hasSum_cutoff_modes a L hL χ hc c hdec
  have hEq : G = SchwartzMap.smulLeftCLM ℂ (fun x => χ x) f := by
    ext1 x
    let eval := (BoundedContinuousFunction.evalCLM ℂ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Amb 2) ℂ)
    have hnow : HasSum (fun k : Mode => c k * (χ x * squareMode a L k x)) (G x) := by
      simpa only [eval, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
        SchwartzMap.toBoundedContinuousFunctionCLM_apply, smul_apply, smul_eq_mul, cutoffMode_apply]
        using eval.hasSum hG
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
    by_cases hχx : χ x = 0
    · have hz : HasSum (fun _ : Mode => (0 : ℂ)) (G x) := by simpa [hχx] using hnow
      simpa [hχx] using hz.unique hasSum_zero
    · have hh := (periodicTest_point a hL f hf hsum (hχ (subset_closure hχx))).mul_left (χ x)
      exact hnow.unique (hh.congr_fun fun k => by ring)
  exact hEq ▸ hG

private theorem compatibility : BesselLocalCompatibility.Stmt := by
  intro n a L ε hL _ χ ψ hc hψ hχs hψs H S hS u z hz g
  let f := SchwartzMap.smulLeftCLM ℂ (fun x => ψ x) g
  have hsub := cutoff_support ψ g
  have hfc : HasCompactSupport f := hψ.of_isClosed_subset isClosed_closure hsub
  have hfs := hsub.trans hψs
  let c := UnitAddTorus.mFourierCoeff (periodicTest a hL f hfs)
  have hp := cutoff_periodic_series a hL χ f hc hfc hχs hfs
  have hfun : SchwartzMap.smulLeftCLM ℂ (fun x => χ x) f =
      SchwartzMap.smulLeftCLM ℂ (fun x => χ x * ψ x) g := by
    ext1 x
    have ht : (fun y : Amb 2 => χ y * ψ y).HasTemperateGrowth :=
      χ.hasTemperateGrowth.mul ψ.hasTemperateGrowth
    dsimp only [f]
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.smulLeftCLM_apply_apply
      χ.hasTemperateGrowth, SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]
    simp only [smul_eq_mul, mul_assoc]
  rw [hfun] at hp
  let U : 𝓢(Amb 2, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n) := u
  have hu : HasSum (fun k : Mode => c (-k) • u (cutoffSquareMode a L (-k) χ hc))
      (u (SchwartzMap.smulLeftCLM ℂ (fun x => χ x * ψ x) g)) := by
    have H := (Equiv.neg Mode).hasSum_iff.mpr (U.hasSum hp)
    refine H.congr_fun fun k => ?_
    exact (U.map_smul (c (-k)) (cutoffSquareMode a L (-k) χ hc)).symm
  refine (hS z g).unique (hu.congr_fun fun k => ?_)
  have hcancel (v : EuclideanSpace ℂ (Fin n)) :
      (negativeWeight ε k)⁻¹ • (((L ^ 2)⁻¹ * negativeWeight ε k) • v) = (L ^ 2)⁻¹ • v := by
    rw [smul_smul, mul_comm ((L ^ 2)⁻¹), inv_mul_cancel_left₀ (negativeWeight_pos ε k).ne']
  rw [hz k, hcancel]
  symm
  rw [show c (-k) = _ from periodicTest_coeff a hL f hfs (-k), neg_neg]
  have he : (∫ x, squareMode a L k x * f x) = ∫ x, ψ x * squareMode a L k x * g x := by
    congr 1
    funext x
    rw [show f x = ψ x • g x from
      SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth g x, smul_eq_mul]
    ring
  rw [he, smul_assoc]
  exact smul_comm ((L ^ 2)⁻¹ : ℝ) _ _

end SigmaModel.Bg.Bessel

namespace SigmaModel.Bg

theorem BesselLocalCompatibility.proof : BesselLocalCompatibility.Stmt := Bessel.compatibility

end SigmaModel.Bg
