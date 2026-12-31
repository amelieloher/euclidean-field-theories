module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Conditional variance across a reverse step

The variance decomposition in Proposition 12.7, paper lines 4258–4261,
for complex observables and probability kernels, with the Brascamp–Lieb
bound extended to the domain of the weak gradient.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix ContDiff Topology

namespace Phi44.Proofs.Average

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Variance of a complex observable. -/
@[expose] public noncomputable def varianceC (μ : Measure X) (F : X → ℂ) : ℝ :=
  ∫ x, ‖F x - ∫ y, F y ∂μ‖ ^ 2 ∂μ

private theorem integrable_centered_sq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    Integrable (fun x => ‖F x - ∫ y, F y ∂μ‖ ^ 2) μ :=
  (hF.sub (memLp_const _)).integrable_norm_pow (by decide)

/-- The variance is the second moment minus the squared mean. -/
public theorem varianceC_eq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    varianceC μ F = (∫ x, ‖F x‖ ^ 2 ∂μ) - ‖∫ x, F x ∂μ‖ ^ 2 := by
  let m := ∫ x, F x ∂μ
  have hi := hF.integrable (by norm_num)
  have hc : Integrable (fun x => F x * conj m) μ := hi.mul_const _
  have hs : Integrable (fun x => ‖F x‖ ^ 2) μ := hF.integrable_norm_pow (by decide)
  have hn : (m * conj m).re = ‖m‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  calc
    varianceC μ F =
        ∫ x, (‖F x‖ ^ 2 + ‖m‖ ^ 2 - 2 * (F x * conj m).re) ∂μ := by
      unfold varianceC
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [Complex.sq_norm, Complex.normSq_sub, m])
    _ = _ := by
      have hsum : Integrable (fun x => ‖F x‖ ^ 2 + ‖m‖ ^ 2) μ :=
        hs.add (integrable_const _)
      have hr : Integrable (fun x => (F x * conj m).re) μ := hc.re
      have hre : (∫ x, (F x * conj m).re ∂μ) = (∫ x, F x * conj m ∂μ).re :=
        integral_re hc
      rw [integral_sub hsum (hr.const_mul (2 : ℝ)),
        integral_add hs (integrable_const _), integral_const_mul, hre,
        integral_mul_const, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      change _ + ‖m‖ ^ 2 - 2 * (m * conj m).re = _ - ‖m‖ ^ 2
      rw [hn]
      ring

/-- The nonnegative lower integral of the centered square agrees with the real
variance, for a square-integrable observable. -/
public theorem lintegral_centered_sq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    (∫⁻ x, ‖F x - ∫ y, F y ∂μ‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (varianceC μ F) := by
  rw [varianceC, ofReal_integral_eq_lintegral_ofReal (integrable_centered_sq μ hF)
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- One step of the reverse martingale decomposition. Iteration splits the
conditional variance into the variances at successive links. -/
public theorem varianceC_comp (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Kernel Y X) [IsMarkovKernel κ]
    {F : X → ℂ} (hF : MemLp F 2 (κ ∘ₘ μ))
    (hκF : ∀ᵐ y ∂μ, MemLp F 2 (κ y))
    (hm : MemLp (fun y => ∫ x, F x ∂κ y) 2 μ) :
    varianceC (κ ∘ₘ μ) F =
      (∫ y, varianceC (κ y) F ∂μ) + varianceC μ (fun y => ∫ x, F x ∂κ y) := by
  let G (y : Y) := ∫ x, F x ∂κ y
  let s (y : Y) := ∫ x, ‖F x‖ ^ 2 ∂κ y
  have hFi := hF.integrable (by norm_num)
  have hFs : Integrable (fun x => ‖F x‖ ^ 2) (κ ∘ₘ μ) := hF.integrable_norm_pow (by decide)
  have hsi : Integrable s μ := by
    simpa only [s, Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hFs
  have hmean : ∫ x, F x ∂(κ ∘ₘ μ) = ∫ y, G y ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hFi ⊢
    exact Kernel.integral_comp hFi
  have hsecond : ∫ x, ‖F x‖ ^ 2 ∂(κ ∘ₘ μ) = ∫ y, s y ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hFs ⊢
    exact Kernel.integral_comp hFs
  have hvariance : (∫ y, varianceC (κ y) F ∂μ) = ∫ y, (s y - ‖G y‖ ^ 2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hκF] with y hy
    exact varianceC_eq (κ y) hy
  rw [varianceC_eq _ hF, varianceC_eq μ hm, hmean, hsecond, hvariance,
    integral_sub hsi (hm.integrable_norm_pow (by decide))]
  ring

section Poincare

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem hessian_unit {W : (S → ℝ) → ℝ} {a : ℝ} (ha : 0 < a)
    (hH : HessianGE a W) (z : S → ℝ) :
    IsUnit (Matrix.of fun i j => sitePartial i (sitePartial j W) z) := by
  let A : Matrix S S ℝ := Matrix.of fun i j => sitePartial i (sitePartial j W) z
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hz : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have h := hH z (u - v)
  have he : (∑ i, ∑ j, (u - v) i * sitePartial i (sitePartial j W) z * (u - v) j) =
      (u - v) ⬝ᵥ (A *ᵥ (u - v)) := by
    simp only [dotProduct, mulVec, A, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [he, hz, dotProduct_zero] at h
  funext i
  have hi := (Finset.single_le_sum (f := fun j => (u - v) j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (nonpos_of_mul_nonpos_right h ha)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

omit [DecidableEq S] in
private theorem real_expGradient_of_compact {F : (S → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) : HasExpGradient F := by
  have hc := hFc.fderiv ℝ
  obtain ⟨K, hK⟩ := (hc.isCompact.image (hF.continuous_fderiv (by simp)).norm).bddAbove
  refine ⟨hF.differentiable (by simp), max 0 K, 0, fun z => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases hz : fderiv ℝ F z = 0
  · rw [hz, norm_zero]
    exact le_max_left _ _
  · exact (hK (Set.mem_image_of_mem _ (subset_tsupport _ hz))).trans (le_max_right _ _)

private theorem real_poincare_compact (hBL : BrascampLieb.Stmt)
    {W : (S → ℝ) → ℝ} {a : ℝ} (ha : 0 < a)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    (F : (S → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    variance F (gibbsLaw W) ≤ a⁻¹ * ∑ i, ∫ z, sitePartial i F z ^ 2 ∂gibbsLaw W := by
  let A (z : S → ℝ) : Matrix S S ℝ := Matrix.of fun i j => sitePartial i (sitePartial j W) z
  let d (z : S → ℝ) := fun i => sitePartial i F z
  let v (z : S → ℝ) := (A z)⁻¹ *ᵥ d z
  have hv (z : S → ℝ) : A z *ᵥ v z = d z := by
    change A z *ᵥ ((A z)⁻¹ *ᵥ d z) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp (hessian_unit ha hH z)), Matrix.one_mulVec]
  obtain ⟨hD, hBL⟩ := hBL S W a ha hW hH
  let := hD.isProbabilityMeasure
  obtain ⟨_, hInt, hvar⟩ := hBL F (real_expGradient_of_compact hF hFc) v
    (fun z i => congrFun (hv z) i)
  have hbound (z : S → ℝ) :
      ∑ i, d z i * v z i ≤ a⁻¹ * ∑ i, d z i ^ 2 := by
    let B := ∑ i, d z i * v z i
    let M := ∑ i, v z i ^ 2
    let N := ∑ i, d z i ^ 2
    have hc : B ^ 2 ≤ N * M := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hl : a * M ≤ B := by
      have hh := hH z (v z)
      have he : (∑ i, ∑ j, v z i * sitePartial i (sitePartial j W) z * v z j) =
          ∑ i, v z i * d z i := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (v z i * ·) (congrFun (hv z) i)
      rw [he] at hh
      simpa only [B, M, mul_comm (d z _)] using hh
    change B ≤ a⁻¹ * N
    by_cases hB : 0 < B
    · have hM : M ≤ B / a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
      have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h := hc.trans (mul_le_mul_of_nonneg_left hM hN)
      apply le_of_mul_le_mul_right _ hB
      calc
        B * B ≤ N * (B / a) := by simpa only [sq] using h
        _ = a⁻¹ * N * B := by ring
    · exact (le_of_not_gt hB).trans (mul_nonneg (inv_nonneg.mpr ha.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hi (i : S) : Integrable (fun z => d z i ^ 2) (gibbsLaw W) := by
    have hf' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    have hc' : HasCompactSupport (fderiv ℝ F) := hFc.fderiv ℝ
    have hC : Continuous (fun z => d z i ^ 2) :=
      (hf'.clm_apply continuous_const).pow 2
    have hK : HasCompactSupport (fun z => d z i ^ 2) :=
      hc'.comp_left (g := fun D : (S → ℝ) →L[ℝ] ℝ => (D (Pi.single i 1)) ^ 2) (by simp)
    exact hC.integrable_of_hasCompactSupport hK
  refine hvar.trans ((integral_mono hInt
    ((integrable_finsetSum _ fun i _ => hi i).const_mul a⁻¹) hbound).trans_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

omit [Fintype S] [DecidableEq S] in
private theorem variance_split (μ : Measure (S → ℝ)) [IsProbabilityMeasure μ]
    {F : (S → ℝ) → ℂ} (hF : MemLp F 2 μ) :
    varianceC μ F = variance (fun z => (F z).re) μ + variance (fun z => (F z).im) μ := by
  have hre : MemLp (fun z => (F z).re) 2 μ := hF.re
  have him : MemLp (fun z => (F z).im) 2 μ := hF.im
  have er : (∫ z, (F z).re ∂μ) = (∫ z, F z ∂μ).re :=
    integral_re (hF.integrable (by norm_num))
  have ei : (∫ z, (F z).im ∂μ) = (∫ z, F z ∂μ).im :=
    integral_im (hF.integrable (by norm_num))
  have hri : Integrable (fun z => (F z).re ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hre.integrable_norm_pow (p := 2) (by decide)
  have hii : Integrable (fun z => (F z).im ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using him.integrable_norm_pow (p := 2) (by decide)
  rw [varianceC_eq _ hF, variance_eq_sub hre, variance_eq_sub him, er, ei]
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Pi.pow_apply]
  rw [integral_add hri hii]
  ring

private theorem poincare_compact (hBL : BrascampLieb.Stmt) {W : (S → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    (hD : HasGibbsDensity W) (F : (S → ℝ) → ℂ)
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    varianceC (gibbsLaw W) F ≤ a⁻¹ * ∑ i, ∫ z, ‖classicalGrad F z i‖ ^ 2 ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hLp : MemLp F 2 μ := hF.continuous.memLp_of_hasCompactSupport hFc
  have hr := real_poincare_compact hBL ha hW hH (fun z => (F z).re)
    (Complex.reCLM.contDiff.comp hF) (hFc.comp_left Complex.zero_re)
  have hi := real_poincare_compact hBL ha hW hH (fun z => (F z).im)
    (Complex.imCLM.contDiff.comp hF) (hFc.comp_left Complex.zero_im)
  have hgrad (z : S → ℝ) (i : S) :
      sitePartial i (fun z => (F z).re) z = (classicalGrad F z i).re ∧
        sitePartial i (fun z => (F z).im) z = (classicalGrad F z i).im := by
    have hf := (hF.differentiable (by simp) z).hasFDerivAt
    constructor
    · change fderiv ℝ (Complex.reCLM ∘ F) z (Pi.single i 1) = _
      rw [(Complex.reCLM.hasFDerivAt.comp z hf).fderiv]
      rfl
    · change fderiv ℝ (Complex.imCLM ∘ F) z (Pi.single i 1) = _
      rw [(Complex.imCLM.hasFDerivAt.comp z hf).fderiv]
      rfl
  rw [variance_split μ hLp]
  refine (add_le_add hr hi).trans_eq ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hCL : Continuous (fun z => classicalGrad F z i) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hCK : HasCompactSupport (fun z => classicalGrad F z i) :=
    (hFc.fderiv ℝ).comp_left (g := fun D : (S → ℝ) →L[ℝ] ℂ => D (Pi.single i 1)) (by simp)
  have hg : MemLp (fun z => classicalGrad F z i) 2 μ := hCL.memLp_of_hasCompactSupport hCK
  have her : Integrable (fun z => (classicalGrad F z i).re ^ 2) μ := by
    have h : MemLp (fun z => (classicalGrad F z i).re) 2 μ := hg.re
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (p := 2) (by decide)
  have hei : Integrable (fun z => (classicalGrad F z i).im ^ 2) μ := by
    have h : MemLp (fun z => (classicalGrad F z i).im) 2 μ := hg.im
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (p := 2) (by decide)
  simp_rw [(hgrad _ i).1, (hgrad _ i).2]
  rw [← integral_add her hei]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change (classicalGrad F z i).re ^ 2 + (classicalGrad F z i).im ^ 2 = ‖classicalGrad F z i‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq])

/-- Extend the Brascamp–Lieb bound from compact smooth observables to
the square-integrable distributional gradient. -/
public theorem weak_poincare (hBL : BrascampLieb.Stmt) {W : (S → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    {F : (S → ℝ) → ℂ} {G : (S → ℝ) → S → ℂ} (hF : IsWeakGrad (gibbsLaw W) F G) :
    varianceC (gibbsLaw W) F ≤ a⁻¹ * ∑ i, ∫ z, ‖G z i‖ ^ 2 ∂gibbsLaw W := by
  let μ := gibbsLaw W
  have hD := (hBL S W a ha hW hH).1
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  apply Lift.weakGradDensity hW.continuous hD
    (fun f D => varianceC μ f ≤ a⁻¹ * ∑ i, ∫ z, ‖D z i‖ ^ 2 ∂μ)
    (poincare_compact hBL ha hW hH hD) _ hF
  intro f D f₀ D₀ hf hD' hf₀ hD₀ ht htD hle
  have hLp1 : MemLp (fun _ : S → ℝ => (1 : ℂ)) 2 μ := memLp_const _
  have hm : Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 (∫ z, f₀ z ∂μ)) := by
    simpa only [map_one, one_mul] using
      OneForm.tendstoIntegralInner (fun _ => hLp1) hf hLp1 hf₀ tendsto_const_nhds ht
  have hv : Tendsto (fun n => varianceC μ (f n)) atTop (𝓝 (varianceC μ f₀)) := by
    simp only [varianceC_eq μ (hf _), varianceC_eq μ hf₀]
    exact (OneForm.tendstoIntegralNormSq hf hf₀ ht).sub (hm.norm.pow 2)
  have hg : Tendsto (fun n => a⁻¹ * ∑ i, ∫ z, ‖D n z i‖ ^ 2 ∂μ) atTop
      (𝓝 (a⁻¹ * ∑ i, ∫ z, ‖D₀ z i‖ ^ 2 ∂μ)) :=
    (tendsto_finsetSum _ (fun i _ => OneForm.tendstoIntegralNormSq
      (fun n => hD' n i) (hD₀ i) (htD i))).const_mul a⁻¹
  exact le_of_tendsto_of_tendsto' hv hg hle

end Poincare

end Phi44.Proofs.Average
