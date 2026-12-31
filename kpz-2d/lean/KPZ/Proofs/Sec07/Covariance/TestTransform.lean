module

public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! The Fourier coefficients of the test numerator from Section 7.2. -/

noncomputable section

open MeasureTheory Function
open scoped FourierTransform Convolution SchwartzMap Laplacian InnerProductSpace LineDeriv ContDiff

namespace KPZ.Covariance

@[expose] public def phase (k x : Plane) : ℂ := Complex.exp ((⟪k, x⟫_ℝ : ℂ) * Complex.I)

@[expose] public def angularTransform (f : Plane → ℝ) (k : Plane) : ℂ :=
  𝓕 (fun x => (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)

public theorem phase_norm (k x : Plane) : ‖phase k x‖ = 1 := by
  simp [phase, Complex.norm_exp]

public theorem angularTransform_eq (f : Plane → ℝ) (k : Plane) :
    angularTransform f k = ∫ x, (f x : ℂ) * phase (-k) x := by
  rw [angularTransform, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  have hp : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = -⟪k, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm x k]
    field_simp [Real.pi_ne_zero]
  rw [hp, phase, inner_neg_left, smul_eq_mul, mul_comm]

public theorem angularTransform_mollifier (η : Mollifier) (k : Plane) :
    angularTransform η k = (cosineTransform η k : ℂ) := by
  let f (x : Plane) := (η x : ℂ) * phase (-k) x
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp η.contDiff.continuous).mul (by unfold phase; fun_prop)
  have hi : Integrable f := by
    refine (η.contDiff.continuous.integrable_of_hasCompactSupport (mollifierCompact η)).norm.mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp [f, phase_norm, Real.norm_eq_abs]
  rw [angularTransform_eq]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with x
    change ((η x : ℂ) * phase (-k) x).re = _
    rw [phase, inner_neg_left, Complex.exp_mul_I]
    simp [Complex.mul_re, ← Complex.ofReal_cos]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi, Complex.ofReal_im]
    let g (x : Plane) := Complex.imCLM (f x)
    change (∫ x, g x) = 0
    have hg (x : Plane) : g (-x) = -g x := by
      have hη : η (-x) = η x := η.radial _ _ (norm_neg _)
      simp only [g, f, hη, phase, inner_neg_right, Complex.imCLM_apply]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.mul_im]
    have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).integral_comp
      (Homeomorph.neg Plane).measurableEmbedding g
    simp_rw [hg, integral_neg] at hn
    linarith

public theorem angularTransform_conv {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g)
    (k : Plane) : angularTransform (f ⋆ g) k = angularTransform f k * angularTransform g k := by
  have hi : Integrable (fun x => (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hj : Integrable (fun x => (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  have hconv : (fun x => ((f ⋆ g) x : ℂ)) = (fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun x => (g x : ℂ)) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, ← Complex.ofReal_mul, integral_complex_ofReal]
  simp only [angularTransform, hconv, Real.fourier_mul_convolution_eq hi hj]

public theorem angularTransform_rescale (f : Plane → ℝ) {d : ℝ} (hd : 0 < d) (k : Plane) :
    angularTransform (rescale d f) k = angularTransform f (d • k) := by
  simp only [angularTransform_eq, rescale, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  let g (x : Plane) := (f x : ℂ) * phase (-(d • k)) x
  have hp (x : Plane) : phase (-k) x = phase (-(d • k)) (d⁻¹ • x) := by
    unfold phase
    rw [inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
    congr 3
    field_simp [hd.ne']
  simp_rw [hp]
  change ((d ^ 2)⁻¹ : ℝ) * (∫ x, g (d⁻¹ • x)) = ∫ x, g x
  rw [Measure.integral_comp_smul_of_nonneg volume g _ (hR := inv_nonneg.mpr hd.le),
    finrank_euclideanSpace_fin]
  simp only [inv_pow, inv_inv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), Complex.ofReal_one, one_mul]

private def dir (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x v

private theorem dir_smooth (v : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dir v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dir_compact (v : Plane) {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dir v f) := hf.fderiv_apply ℝ v

private theorem angularTransform_dir (v : Plane) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (k : Plane) :
    angularTransform (dir v f) k = (⟪k, v⟫_ℝ : ℂ) * Complex.I * angularTransform f k := by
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
  simp only [angularTransform, z, real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_inv]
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

public theorem conv_regular {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (f ⋆ g) ∧ HasCompactSupport (f ⋆ g) :=
  ⟨hgc.contDiff_convolution_right _ (hf.continuous.integrable_of_hasCompactSupport hfc).locallyIntegrable hg,
    hfc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgc⟩

public theorem angularTransform_lap_neg {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (k : Plane) :
    angularTransform (fun x => -Δ f x) k = (‖k‖ ^ 2 : ℝ) * angularTransform f k := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq hc hf]
  have hi (i : Fin 2) : Integrable (fun x =>
      (dir (b i) (dir (b i) f) x : ℂ) * phase (-k) x) := by
    have hc' := dir_compact (b i) (dir_compact (b i) hc)
    have hf' := dir_smooth (b i) (dir_smooth (b i) hf)
    have hc'' : Continuous (fun x => (dir (b i) (dir (b i) f) x : ℂ) * phase (-k) x) :=
      (Complex.continuous_ofReal.comp hf'.continuous).mul (by unfold phase; fun_prop)
    exact (hf'.continuous.integrable_of_hasCompactSupport hc').norm.mono' hc''.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [phase_norm, Real.norm_eq_abs])
  rw [angularTransform_eq]
  simp only [Complex.ofReal_neg, Complex.ofReal_sum, neg_mul, Finset.sum_mul, integral_neg]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [← angularTransform_eq, angularTransform_dir _ (dir_compact _ hc) (dir_smooth _ hf),
    angularTransform_dir _ hc hf]
  have he (i : Fin 2) : (⟪k, b i⟫_ℝ : ℂ) * Complex.I *
      ((⟪k, b i⟫_ℝ : ℂ) * Complex.I * angularTransform f k) =
        -(↑(⟪k, b i⟫_ℝ ^ 2) : ℂ) * angularTransform f k := by
    push_cast
    rw [show (⟪k, b i⟫_ℝ : ℂ) * Complex.I *
      ((⟪k, b i⟫_ℝ : ℂ) * Complex.I * angularTransform f k) =
        Complex.I ^ 2 * ((⟪k, b i⟫_ℝ : ℂ) ^ 2 * angularTransform f k) by ring, Complex.I_sq]
    ring
  simp_rw [he, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, ← Complex.ofReal_sum,
    b.sum_sq_inner_left]

public theorem radial_regular (ψ : MatrixBump) :
    ContDiff ℝ ∞ (radialTestNumerator ψ) ∧ HasCompactSupport (radialTestNumerator ψ) := by
  obtain ⟨hs, hc⟩ := conv_regular ψ.val.contDiff (mollifierCompact ψ.val)
    ψ.val.contDiff (mollifierCompact ψ.val)
  unfold radialTestNumerator
  rw [laplacian_eq hc hs]
  refine ⟨(ContDiff.sum fun i (_ : i ∈ Finset.univ) => dir_smooth _ (dir_smooth _ hs)).neg, ?_⟩
  simp only [Fin.sum_univ_two]
  exact ((dir_compact _ (dir_compact _ hc)).add (dir_compact _ (dir_compact _ hc))).neg

public theorem radial_transform (ψ : MatrixBump) (k : Plane) :
    angularTransform (radialTestNumerator ψ) k = (‖k‖ ^ 2 : ℝ) * (cosineTransform ψ.val k : ℂ) ^ 2 := by
  obtain ⟨hs, hc⟩ := conv_regular ψ.val.contDiff (mollifierCompact ψ.val)
    ψ.val.contDiff (mollifierCompact ψ.val)
  have hi : Integrable (ψ.val : Plane → ℝ) := ψ.val.contDiff.continuous.integrable_of_hasCompactSupport (mollifierCompact ψ.val)
  change angularTransform (fun x => -Δ ((ψ.val : Plane → ℝ) ⋆ (ψ.val : Plane → ℝ)) x) k = _
  rw [angularTransform_lap_neg hc hs, angularTransform_conv hi hi,
    angularTransform_mollifier]
  simp only [pow_two]

public theorem autocorr_regular (η : Mollifier) :
    ContDiff ℝ ∞ η.autocorr ∧ HasCompactSupport η.autocorr := by
  have he : (fun x : Plane => η (-x)) = (η : Plane → ℝ) := funext fun x => η.radial _ _ (norm_neg x)
  rw [Mollifier.autocorr, he]
  exact conv_regular η.contDiff (mollifierCompact η) η.contDiff (mollifierCompact η)

public theorem autocorr_transform (η : Mollifier) (k : Plane) :
    angularTransform η.autocorr k = (cosineTransform η k : ℂ) ^ 2 := by
  have he : (fun x : Plane => η (-x)) = (η : Plane → ℝ) := funext fun x => η.radial _ _ (norm_neg x)
  have hi : Integrable (η : Plane → ℝ) := η.contDiff.continuous.integrable_of_hasCompactSupport (mollifierCompact η)
  rw [Mollifier.autocorr, he, angularTransform_conv hi hi, angularTransform_mollifier, pow_two]

public theorem cutoff_regular (η : Mollifier) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (rescale d η.autocorr) ∧ HasCompactSupport (rescale d η.autocorr) := by
  obtain ⟨hs, hc⟩ := autocorr_regular η
  refine ⟨contDiff_const.mul (hs.comp (contDiff_const_smul d⁻¹)), ?_⟩
  obtain ⟨K, hK, hz⟩ := exists_compact_iff_hasCompactSupport.2 hc
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (M₁ := Plane) (Units.mk0 d⁻¹ (inv_ne_zero hd.ne'))
  refine exists_compact_iff_hasCompactSupport.mp ⟨e ⁻¹' K, e.toHomeomorph.isCompact_preimage.mpr hK, ?_⟩
  intro x hx
  exact mul_eq_zero_of_right _ (hz _ hx)

private theorem test_eq_dir (η : Mollifier) (ψ : MatrixBump) (d : ℝ) :
    directionalTestNumerator η ψ d 0 =
      dir (EuclideanSpace.basisFun (Fin 2) ℝ 0) (rescale d η.autocorr ⋆ radialTestNumerator ψ) := by
  ext x
  rw [directionalTestNumerator, dir, ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

public theorem test_regular (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (directionalTestNumerator η ψ d 0) ∧
    HasCompactSupport (directionalTestNumerator η ψ d 0) := by
  obtain ⟨hη, hηc⟩ := cutoff_regular η hd
  obtain ⟨hψ, hψc⟩ := radial_regular ψ
  obtain ⟨hs, hc⟩ := conv_regular hη hηc hψ hψc
  rw [test_eq_dir]
  exact ⟨dir_smooth _ hs, dir_compact _ hc⟩

public theorem test_transform (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) (k : Plane) :
    angularTransform (directionalTestNumerator η ψ d 0) k =
      (k 0 : ℂ) * Complex.I * ((‖k‖ ^ 2 : ℝ) : ℂ) *
        (cosineTransform η (d • k) : ℂ) ^ 2 * (cosineTransform ψ.val k : ℂ) ^ 2 := by
  obtain ⟨hη, hηc⟩ := cutoff_regular η hd
  obtain ⟨hψ, hψc⟩ := radial_regular ψ
  obtain ⟨hs, hc⟩ := conv_regular hη hηc hψ hψc
  rw [test_eq_dir, angularTransform_dir _ hc hs, EuclideanSpace.inner_basisFun_real,
    angularTransform_conv (hη.continuous.integrable_of_hasCompactSupport hηc)
      (hψ.continuous.integrable_of_hasCompactSupport hψc),
    angularTransform_rescale _ hd, autocorr_transform, radial_transform]
  ring

public theorem conv_support {f g : Plane → ℝ} {a b : ℝ}
    (hf : support f ⊆ Metric.closedBall 0 a) (hg : support g ⊆ Metric.closedBall 0 b) :
    support (f ⋆ g) ⊆ Metric.closedBall 0 (a + b) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  have hy' : ‖y‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hf hy
  have hz' : ‖z‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hg hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using (norm_add_le y z).trans (add_le_add hy' hz')

private theorem dir_support (v : Plane) {f : Plane → ℝ} {a : ℝ}
    (hf : support f ⊆ Metric.closedBall 0 a) :
    support (dir v f) ⊆ Metric.closedBall 0 a :=
  subset_tsupport _ |>.trans ((tsupport_fderiv_apply_subset ℝ v).trans
    (closure_minimal hf Metric.isClosed_closedBall))

public theorem radial_support (ψ : MatrixBump) :
    support (radialTestNumerator ψ) ⊆ Metric.closedBall 0 (1 / 16) := by
  obtain ⟨hs, hc⟩ := conv_regular ψ.val.contDiff (mollifierCompact ψ.val)
    ψ.val.contDiff (mollifierCompact ψ.val)
  have h := conv_support ψ.property ψ.property
  have h' (i : Fin 2) := dir_support (EuclideanSpace.basisFun (Fin 2) ℝ i)
    (dir_support (EuclideanSpace.basisFun (Fin 2) ℝ i) h)
  intro x hx
  by_contra hn
  have hz (i : Fin 2) : dir (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (dir (EuclideanSpace.basisFun (Fin 2) ℝ i) ((ψ.val : Plane → ℝ) ⋆ ψ.val)) x = 0 := by
    refine notMem_support.mp fun hm => hn ?_
    have := h' i hm
    norm_num at this ⊢
    exact this
  exact hx (by simp only [radialTestNumerator, laplacian_eq hc hs, hz, Finset.sum_const_zero, neg_zero])

public theorem test_support (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    support (directionalTestNumerator η ψ d 0) ⊆ Metric.closedBall 0 (5 / 16) := by
  have he : (fun x : Plane => η (-x)) = (η : Plane → ℝ) := funext fun x => η.radial _ _ (norm_neg x)
  have hc : support η.autocorr ⊆ Metric.closedBall 0 (1 / 4) := by
    rw [Mollifier.autocorr, he]
    convert conv_support η.support_subset η.support_subset using 2
    norm_num
  have hr : support (rescale d η.autocorr) ⊆ Metric.closedBall 0 (d / 4) := by
    intro x hx
    have hh := hc (show d⁻¹ • x ∈ support η.autocorr from
      fun hz => hx (by rw [rescale, hz, mul_zero]))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      ← div_eq_inv_mul, div_le_iff₀ hd] at hh
    simpa [Metric.mem_closedBall, dist_zero_right, div_eq_mul_inv, mul_comm] using hh
  rw [test_eq_dir]
  exact (dir_support _ (conv_support hr (radial_support ψ))).trans
    (Metric.closedBall_subset_closedBall (by linarith))

end KPZ.Covariance
