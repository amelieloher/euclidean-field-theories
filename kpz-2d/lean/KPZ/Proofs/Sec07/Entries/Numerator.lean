module

public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Sec07.Covariance.Spectrum
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Regularity, parity, and cutoff convergence of the matrix test numerators.
The directional differentiation and support arguments hold for both coordinates. -/

public noncomputable section

open MeasureTheory Function
open scoped FourierTransform Convolution SchwartzMap Laplacian InnerProductSpace LineDeriv ContDiff

namespace KPZ.MatrixEntryProof

open Covariance (mollifierCompact)

private def dir (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x v

private theorem dir_smooth (v : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dir v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dir_compact (v : Plane) {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dir v f) := hf.fderiv_apply ℝ v

private theorem angularTransform_dir (v : Plane) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (k : Plane) :
    Covariance.angularTransform (dir v f) k = (⟪k, v⟫_ℝ : ℂ) * Complex.I * Covariance.angularTransform f k := by
  let F := SchwartzMap.postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hf)
  have hF (x : Plane) : F x = (f x : ℂ) := rfl
  have hdir (x : Plane) : (∂_{v} F) x = (dir v f x : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show ⇑F = Complex.ofRealCLM ∘ f from funext hF,
      fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable (by simp) x)]
    rw [Complex.ofRealCLM.fderiv]
    rfl
  let z : Plane := (2 * Real.pi)⁻¹ • k
  change 𝓕 (fun x => (dir v f x : ℂ)) z = _
  rw [← funext hdir, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  rw [smul_eq_mul, Complex.real_smul, SchwartzMap.fourier_coe, funext hF]
  simp only [Covariance.angularTransform, z, real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [Real.pi_ne_zero]
  norm_num

private theorem laplacian_eq {f : Plane → ℝ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x => ∑ i : Fin 2, dir (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (dir (EuclideanSpace.basisFun (Fin 2) ℝ i) f) x := by
  let F := hc.toSchwartzMap hf
  ext x
  change Δ (⇑F) x = _
  rw [← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun _ _),
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  congr 1

private theorem test_eq_dir (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (i : Fin 2) :
    directionalTestNumerator η ψ d i =
      dir (EuclideanSpace.basisFun (Fin 2) ℝ i) (rescale d η.autocorr ⋆ radialTestNumerator ψ) := by
  ext x
  rw [directionalTestNumerator, dir, ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

public theorem test_regular (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) (i : Fin 2) :
    ContDiff ℝ ∞ (directionalTestNumerator η ψ d i) ∧
    HasCompactSupport (directionalTestNumerator η ψ d i) := by
  obtain ⟨hη, hηc⟩ := KPZ.Covariance.cutoff_regular η hd
  obtain ⟨hψ, hψc⟩ := KPZ.Covariance.radial_regular ψ
  obtain ⟨hs, hc⟩ := KPZ.Covariance.conv_regular hη hηc hψ hψc
  rw [test_eq_dir]
  exact ⟨dir_smooth _ hs, dir_compact _ hc⟩

private theorem dir_support (v : Plane) {f : Plane → ℝ} {a : ℝ}
    (hf : support f ⊆ Metric.closedBall 0 a) :
    support (dir v f) ⊆ Metric.closedBall 0 a :=
  subset_tsupport _ |>.trans ((tsupport_fderiv_apply_subset ℝ v).trans
    (closure_minimal hf Metric.isClosed_closedBall))

public theorem test_support (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (i : Fin 2) :
    support (directionalTestNumerator η ψ d i) ⊆ Metric.closedBall 0 (5 / 16) := by
  have he : (fun x : Plane => η (-x)) = (η : Plane → ℝ) := funext fun x => η.radial _ _ (norm_neg x)
  have hc : support η.autocorr ⊆ Metric.closedBall 0 (1 / 4) := by
    rw [Mollifier.autocorr, he]
    convert KPZ.Covariance.conv_support η.support_subset η.support_subset using 2
    norm_num
  have hr : support (rescale d η.autocorr) ⊆ Metric.closedBall 0 (d / 4) := by
    intro x hx
    have hh := hc (show d⁻¹ • x ∈ support η.autocorr from
      fun hz => hx (by rw [rescale, hz, mul_zero]))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      ← div_eq_inv_mul, div_le_iff₀ hd] at hh
    simpa [Metric.mem_closedBall, dist_zero_right, div_eq_mul_inv, mul_comm] using hh
  rw [test_eq_dir]
  exact (dir_support _ (KPZ.Covariance.conv_support hr (KPZ.Covariance.radial_support ψ))).trans
    (Metric.closedBall_subset_closedBall (by linarith))

private theorem dir_parity (v : Plane) {f : Plane → ℝ} (hf : Differentiable ℝ f)
    {e : ℝ} (he : ∀ x, f (-x) = e * f x) (x : Plane) :
    dir v f (-x) = -e * dir v f x := by
  let N := -(ContinuousLinearMap.id ℝ Plane)
  have heq : f ∘ N = fun y => e * f y := funext he
  have hh := congrArg (fun q : Plane → ℝ => fderiv ℝ q x v) heq
  rw [fderiv_comp x (hf _) N.differentiableAt, N.fderiv, fderiv_const_mul (hf x)] at hh
  change fderiv ℝ f (-x) (-v) = e * fderiv ℝ f x v at hh
  rw [map_neg] at hh
  unfold dir
  linarith

theorem radial_even (ψ : MatrixBump) (x : Plane) :
    radialTestNumerator ψ (-x) = radialTestNumerator ψ x := by
  let q := (ψ.val : Plane → ℝ) ⋆ ψ.val
  obtain ⟨hs, hc⟩ := KPZ.Covariance.conv_regular ψ.val.contDiff (mollifierCompact ψ.val)
    ψ.val.contDiff (mollifierCompact ψ.val)
  have hq (y : Plane) : q (-y) = (1 : ℝ) * q y := by
    rw [one_mul]
    exact convolution_neg_of_neg_eq (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (ae_of_all _ (fun x => ψ.val.radial _ _ (norm_neg x))) (ae_of_all _ (fun x => ψ.val.radial _ _ (norm_neg x)))
  unfold radialTestNumerator
  rw [laplacian_eq hc hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have he := dir_parity v ((dir_smooth v hs).differentiable (by simp))
    (dir_parity v (hs.differentiable (by simp)) hq) x
  simpa only [neg_neg, one_mul] using he

theorem directional_odd (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d)
    (i : Fin 2) (x : Plane) :
    directionalTestNumerator η ψ d i (-x) = -directionalTestNumerator η ψ d i x := by
  obtain ⟨hρ, hρc⟩ := KPZ.Covariance.cutoff_regular η hd
  obtain ⟨hf, hfc⟩ := KPZ.Covariance.radial_regular ψ
  have hρe (x : Plane) : rescale d η.autocorr (-x) = rescale d η.autocorr x := by
    have he : (fun y : Plane => η (-y)) = (η : Plane → ℝ) := funext (fun x => η.radial _ _ (norm_neg x))
    unfold rescale Mollifier.autocorr
    rw [he, smul_neg]
    congr 1
    exact convolution_neg_of_neg_eq (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (ae_of_all _ (fun x => η.radial _ _ (norm_neg x))) (ae_of_all _ (fun x => η.radial _ _ (norm_neg x)))
  rw [test_eq_dir]
  simpa only [neg_one_mul] using dir_parity _ ((KPZ.Covariance.conv_regular hρ hρc hf
    hfc).1.differentiable (by simp))
    (fun y => (convolution_neg_of_neg_eq (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (ae_of_all _ hρe) (ae_of_all _ (radial_even ψ)) (x := y)).trans (one_mul _).symm) x

private theorem dir_integral_zero (v : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∫ x, dir v f x = 0 := by
  have ht := angularTransform_dir v hc hf 0
  simp only [Covariance.angularTransform_eq, neg_zero, Covariance.phase, inner_zero_left,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal] at ht
  exact Complex.ofReal_eq_zero.mp ht

theorem radial_integral_zero (ψ : MatrixBump) : ∫ x, radialTestNumerator ψ x = 0 := by
  obtain ⟨hs, hc⟩ := KPZ.Covariance.conv_regular ψ.val.contDiff (mollifierCompact ψ.val)
    ψ.val.contDiff (mollifierCompact ψ.val)
  unfold radialTestNumerator
  rw [laplacian_eq hc hs, integral_neg, integral_finsetSum]
  · simp only [dir_integral_zero _ (dir_smooth _ hs) (dir_compact _ hc), Finset.sum_const_zero, neg_zero]
  · intro i _
    exact (dir_smooth _ (dir_smooth _ hs)).continuous.integrable_of_hasCompactSupport
      (dir_compact _ (dir_compact _ hc))

theorem directional_integral_zero (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d)
    (i : Fin 2) : ∫ x, directionalTestNumerator η ψ d i x = 0 := by
  obtain ⟨hρ, hρc⟩ := KPZ.Covariance.cutoff_regular η hd
  obtain ⟨hf, hfc⟩ := KPZ.Covariance.radial_regular ψ
  obtain ⟨hs, hc⟩ := KPZ.Covariance.conv_regular hρ hρc hf hfc
  rw [test_eq_dir]
  exact dir_integral_zero _ hs hc

/-- The limiting directional numerator is the unsmoothed derivative of the radial numerator. -/
@[expose] def planeDirectionalNumerator (ψ : MatrixBump) (i : Fin 2) : Plane → ℝ :=
  fun x => fderiv ℝ (radialTestNumerator ψ) x (EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem plane_directional_support (ψ : MatrixBump) (i : Fin 2) :
    support (planeDirectionalNumerator ψ i) ⊆ Metric.closedBall 0 (1 / 16) :=
  dir_support _ (KPZ.Covariance.radial_support ψ)

theorem plane_directional_regular (ψ : MatrixBump) (i : Fin 2) :
    ContDiff ℝ ∞ (planeDirectionalNumerator ψ i) ∧ HasCompactSupport (planeDirectionalNumerator ψ i) :=
  ⟨dir_smooth _ (KPZ.Covariance.radial_regular ψ).1, dir_compact _ (KPZ.Covariance.radial_regular
    ψ).2⟩

private theorem directional_integral (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d)
    (i : Fin 2) (x : Plane) :
    directionalTestNumerator η ψ d i x =
      ∫ y, rescale d η.autocorr y * planeDirectionalNumerator ψ i (x - y) := by
  obtain ⟨hρ, hρc⟩ := KPZ.Covariance.cutoff_regular η hd
  obtain ⟨hf, hfc⟩ := KPZ.Covariance.radial_regular ψ
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hD := (hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (hρ.continuous.integrable_of_hasCompactSupport hρc).locallyIntegrable
    (hf.of_le (by simp)) x).fderiv
  rw [test_eq_dir, dir, hD, convolution_def, ContinuousLinearMap.integral_apply]
  · rfl
  · have hcont : Continuous fun y => rescale d η.autocorr y • fderiv ℝ (radialTestNumerator ψ) (x - y) :=
      hρ.continuous.smul ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport (μ := volume) (hρc.smul_right)

theorem cutoff_approximation (η : Mollifier) (ψ : MatrixBump) (i : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → ∀ x,
      |directionalTestNumerator η ψ d i x - planeDirectionalNumerator ψ i x| ≤ B * d := by
  let q := planeDirectionalNumerator ψ i
  obtain ⟨hq, hqc⟩ := plane_directional_regular ψ i
  obtain ⟨L, hL⟩ := ((hqc.fderiv ℝ).isCompact_range
      (hq.continuous_fderiv (by simp))).isBounded.exists_norm_le
  let K := Real.toNNReal L
  have hLip : LipschitzWith K q := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hq.differentiable (by simp))
    intro x
    exact (hL _ ⟨x, rfl⟩).trans (by exact Real.le_coe_toNNReal L)
  refine ⟨K / 4, by positivity, ?_⟩
  intro d hd x
  obtain ⟨hρ, hρc⟩ := KPZ.Covariance.cutoff_regular η hd
  let ρ := rescale d η.autocorr
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hn := resolvent_rescale_autocorr_nonneg η (d := d)
  have hm : (∫ y, ρ y) = 1 := by
    have hh := resolvent_lintegral_rescale_autocorr η hd
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hn), ← ENNReal.ofReal_one] at hh
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) zero_le_one).mp hh
  have hcont : Continuous fun y => ρ y * q (x - y) := hρ.continuous.mul
    (hq.continuous.comp (continuous_const.sub continuous_id))
  have hi := hcont.integrable_of_hasCompactSupport (μ := volume) (hρc.mul_right)
  change |directionalTestNumerator η ψ d i x - q x| ≤ _
  rw [directional_integral η ψ hd, show q x = ∫ y, ρ y * q x by rw [integral_mul_const, hm, one_mul],
    ← integral_sub hi (hρi.mul_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, ρ y * (K * (d / 4)) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hρi.mul_const _)
      filter_upwards with y
      by_cases hy : ‖y‖ ≤ d / 4
      · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hn y)]
        apply mul_le_mul_of_nonneg_left _ (hn y)
        have hdist := hLip.dist_le_mul (x - y) x
        rw [dist_eq_norm (x - y) x, show x - y - x = -y by abel, norm_neg] at hdist
        exact hdist.trans (mul_le_mul_of_nonneg_left hy K.coe_nonneg)
      · have hz := resolvent_rescale_autocorr_vanishes η hd (lt_of_not_ge hy)
        change ρ y = 0 at hz
        simp only [hz, zero_mul, sub_self, norm_zero, le_rfl]
    _ = _ := by rw [integral_mul_const, hm, one_mul]; ring

end KPZ.MatrixEntryProof
