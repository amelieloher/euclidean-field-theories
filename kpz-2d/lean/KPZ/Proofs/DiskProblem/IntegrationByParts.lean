module

public import KPZ.Defs.Disk
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integration by parts on the disk

For compactly supported tests, the plane integration-by-parts identity restricts
to the disk. This is the identity used in the proof of Proposition 5.4.
-/

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

namespace KPZ.DiskProblem

public noncomputable section

/-- Smooth compactly supported variations have compact support in the plane. -/
theorem compactSupport_diskVariation {φ : Plane → ℝ} (hφ : φ ∈ smoothDiskVariations) :
    HasCompactSupport φ :=
  (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset (isClosed_tsupport φ)
    (hφ.2.trans ball_subset_closedBall)

/-- The gradient of a smooth real function is continuous. -/
theorem continuous_diskGradient {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem integral_partial_in_disk {f φ : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hφ : φ ∈ smoothDiskVariations) (e : Plane) :
    (∫ x, fderiv ℝ f x e * fderiv ℝ φ x e ∂diskVolume) =
      -(∫ x, iteratedFDeriv ℝ 2 f x ![e, e] * φ x ∂diskVolume) := by
  let F (x : Plane) := fderiv ℝ f x e
  have hF : ContDiff ℝ 1 F := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp hfd
  have hφ₁ := (contDiff_infty.mp hφ.1) 1
  have hφc := compactSupport_diskVariation hφ
  have hderiv : Continuous (fun x => fderiv ℝ F x e) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₀ : Integrable (fun x => fderiv ℝ F x e * φ x) :=
    (hderiv.mul hφ₁.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hi₁ : Integrable (fun x => F x * fderiv ℝ φ x e) :=
    (hF.continuous.mul hdφ).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ e).mul_left
  have hi₂ : Integrable (fun x => F x * φ x) :=
    (hF.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₀ hi₁ hi₂
    (fun x _ => hF.differentiable one_ne_zero x)
    (fun x _ => hφ₁.differentiable one_ne_zero x)
  have he₀ : (∫ x, fderiv ℝ F x e * φ x ∂diskVolume) =
      ∫ x, fderiv ℝ F x e * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hφ.2 hh)), mul_zero]
  have he₁ : (∫ x, F x * fderiv ℝ φ x e ∂diskVolume) = ∫ x, F x * fderiv ℝ φ x e := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hφ.2 (tsupport_fderiv_subset ℝ hh)))
    rw [hz, zero_apply, mul_zero]
  have he₂ (x : Plane) : iteratedFDeriv ℝ 2 f x ![e, e] = fderiv ℝ F x e := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]
    have hd : HasFDerivAt (fun y => fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) x) x := by
      have hh := (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2
      exact (hh.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hF' := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt).comp x hd
    change (fderiv ℝ (fderiv ℝ f) x) e e = fderiv ℝ F x e
    rw [show fderiv ℝ F x = _ from hF'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  simp_rw [he₂]
  exact he₁.trans (he.trans (congrArg Neg.neg he₀.symm))

/-- Green's identity with a smooth compactly supported variation on the disk. -/
theorem integral_diskGradient_inner {f φ : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hφ : φ ∈ smoothDiskVariations) :
    (∫ x, ⟪gradient f x, gradient φ x⟫ ∂diskVolume) =
      -(∫ x, Δ f x * φ x ∂diskVolume) := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  have hg (w : Plane → ℝ) (x e : Plane) :
      ⟪gradient w x, e⟫ = fderiv ℝ w x e := by
    change (InnerProductSpace.toDual ℝ Plane ((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ w x))) e = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hinner (x : Plane) : ⟪gradient f x, gradient φ x⟫ =
      ∑ i, fderiv ℝ f x (B i) * fderiv ℝ φ x (B i) := by
    calc
      _ = ⟪gradient f x, ∑ i, ⟪B i, gradient φ x⟫ • B i⟫ := by rw [B.sum_repr']
      _ = _ := by
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_right, real_inner_comm (gradient φ x) (B i), hg, hg, mul_comm]
  have hi (i : Fin 2) : Integrable (fun x => fderiv ℝ f x (B i) * fderiv ℝ φ x (B i))
      diskVolume := by
    apply Integrable.restrict
    refine (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport ?_
    exact ((compactSupport_diskVariation hφ).fderiv_apply ℝ (B i)).mul_left
  have hj (i : Fin 2) : Integrable (fun x => iteratedFDeriv ℝ 2 f x ![B i, B i] * φ x)
      diskVolume := by
    apply Integrable.restrict
    have hc : Continuous (fun x => iteratedFDeriv ℝ 2 f x ![B i, B i]) :=
      (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv le_rfl)
    exact (hc.mul hφ.1.continuous).integrable_of_hasCompactSupport
      (compactSupport_diskVariation hφ).mul_left
  simp_rw [hinner, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f B,
    Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_partial_in_disk hf hφ (B i)

/-- Product rule for the real gradient on the plane. -/
theorem diskGradient_mul {f g : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  simp only [toDual_gradient, map_add, map_smul]
  exact (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

private def halfSq (x : Plane) := ‖x‖ ^ 2 / 2

private theorem gradient_halfSq : gradient halfSq = id := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt halfSq (innerSL ℝ x) x
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have he : (1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ x = innerSL ℝ x := by
    rw [two_nsmul, ← two_smul ℝ, smul_smul]
    norm_num
  rw [he] at hh
  unfold halfSq
  simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm (2 : ℝ)⁻¹] using hh

private theorem laplacian_halfSq (x : Plane) : Δ halfSq x = 2 := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis halfSq B]
  have h : fderiv ℝ halfSq = fun y => innerSL ℝ y := by
    funext y
    rw [← toDual_gradient, gradient_halfSq]
    rfl
  have h₂ (e : Plane) : iteratedFDeriv ℝ 2 halfSq x ![e, e] = ‖e‖ ^ 2 := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, h,
      (show fderiv ℝ (fun y : Plane => innerSL ℝ y) x = innerSL ℝ from
        (ContinuousLinearMap.hasFDerivAt _).fderiv)]
    change innerSL ℝ e e = ‖e‖ ^ 2
    exact (innerSL_apply_apply ℝ e e).trans (real_inner_self_eq_norm_sq e)
  simp only [h₂, B.orthonormal.norm_eq_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]

/-- Poincaré's inequality for compactly supported smooth disk variations. -/
theorem poincare_diskVariation {φ : Plane → ℝ} (hφ : φ ∈ smoothDiskVariations) :
    (∫ x, (φ x) ^ 2 ∂diskVolume) ≤ ∫ x, ‖gradient φ x‖ ^ 2 ∂diskVolume := by
  let ψ := fun x => φ x * φ x
  have hg : ψ ∈ smoothDiskVariations := by
    refine ⟨hφ.1.mul hφ.1, ?_⟩
    have hsub : Function.support ψ ⊆ Function.support φ := by
      intro x hx h
      exact hx (by simp [ψ, h])
    exact (closure_mono hsub).trans hφ.2
  have hh : ContDiff ℝ 2 halfSq := by
    unfold halfSq
    exact (contDiff_norm_sq ℝ).div_const 2
  have hφ₁ := (contDiff_infty.mp hφ.1) 1
  have hφd := hφ₁.differentiable one_ne_zero
  have hψ (x : Plane) : gradient ψ x = φ x • gradient φ x + φ x • gradient φ x :=
    diskGradient_mul (hφd x) (hφd x)
  have hi := integral_diskGradient_inner hh hg
  rw [gradient_halfSq] at hi
  simp only [laplacian_halfSq, integral_const_mul] at hi
  have hint {g : Plane → ℝ} (hg : Continuous g) : Integrable g diskVolume :=
    IntegrableOn.mono_set
      (hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : Plane) 1))
      ball_subset_closedBall
  have hf : Integrable (fun x => φ x ^ 2) diskVolume := hint (hφ.1.continuous.pow 2)
  have hd : Integrable (fun x => ‖gradient φ x‖ ^ 2) diskVolume :=
    hint ((continuous_diskGradient hφ₁).norm.pow 2)
  have hc := hint (continuous_id.inner (continuous_diskGradient ((contDiff_infty.mp hg.1) 1)))
  have hineq : (∫ x, -⟪x, gradient ψ x⟫ ∂diskVolume) ≤
      ∫ x, (φ x ^ 2 + ‖gradient φ x‖ ^ 2) ∂diskVolume := by
    apply integral_mono_ae hc.neg (hf.add hd)
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet]
      with x hx
    have hx₀ : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    have hl := sq_nonneg ‖φ x • x + gradient φ x‖
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left] at hl
    have hbound : φ x ^ 2 * ‖x‖ ^ 2 ≤ φ x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx₀.le) (sq_nonneg _)
    change -⟪x, gradient ψ x⟫ ≤ φ x ^ 2 + ‖gradient φ x‖ ^ 2
    simp only [hψ, inner_add_right, real_inner_smul_right]
    nlinarith only [hl, hbound]
  rw [integral_neg, integral_add hf hd] at hineq
  have he : (∫ x, ψ x ∂diskVolume) = ∫ x, φ x ^ 2 ∂diskVolume := by
    simp only [ψ, pow_two]
  change (∫ x, ⟪x, gradient ψ x⟫ ∂diskVolume) = -(2 * ∫ x, ψ x ∂diskVolume) at hi
  rw [hi, he] at hineq
  linarith only [hineq]

end

end KPZ.DiskProblem
