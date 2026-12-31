module

public import KPZ.Proofs.Sec05.Gauss.FreeOscillator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Extend Gaussian divergence integration by parts with cutoffs. Only the
divergence itself needs a global integrability bound on the derivative.
-/

open Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def gauss_div_bump : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_div_bump_deriv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ ((gauss_div_bump (E := E)) : E → ℝ) x‖ ≤ C := by
  let f := fderiv ℝ ((gauss_div_bump (E := E)) : E → ℝ)
  have hc : HasCompactSupport f := (gauss_div_bump (E := E)).hasCompactSupport.fderiv ℝ
  have H : Continuous f := ((gauss_div_bump (E := E)).contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := ((show IsCompact (tsupport f) from hc).image H.norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  change ‖f x‖ ≤ _
  by_cases hx : x ∈ tsupport f
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_left _ _

/-- Gaussian divergence integration by parts for an integrable smooth field
whose divergence and radial pairing are integrable. -/
public theorem gauss_integral_divergence_cutoff {B : E → E} (hB : ContDiff ℝ 1 B)
    (hi : Integrable B (stdGaussian E))
    (hdiv : Integrable (gaussDivergence B) (stdGaussian E))
    (hpair : Integrable (fun x => inner ℝ x (B x)) (stdGaussian E)) :
    (∫ x, gaussDivergence B x ∂stdGaussian E) = ∫ x, inner ℝ x (B x) ∂stdGaussian E := by
  let μ := stdGaussian E
  let scale (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let L (k : ℕ) : E →L[ℝ] E := scale k • ContinuousLinearMap.id ℝ E
  let α (k : ℕ) (x : E) : ℝ := (gauss_div_bump (E := E)) (L k x)
  let F (k : ℕ) (x : E) : E := α k x • B x
  have ha (k : ℕ) : ContDiff ℝ 1 (α k) := (gauss_div_bump (E := E)).contDiff.comp (L k).contDiff
  have hF (k : ℕ) : ContDiff ℝ 1 (F k) := (ha k).smul hB
  have hL (k : ℕ) : ‖L k‖ ≤ 1 := by
    change ‖((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ _
    have hk : (1 : ℝ) ≤ k + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      ((inv_le_one₀ (by positivity : 0 < (k : ℝ) + 1)).mpr hk)
  have hα₁ (k : ℕ) (x : E) : ‖α k x‖ ≤ 1 := by
    change ‖(gauss_div_bump (E := E) : ContDiffBump (0 : E)) (L k x)‖ ≤ 1
    rw [Real.norm_of_nonneg gauss_div_bump.nonneg]
    exact gauss_div_bump.le_one
  obtain ⟨C, hC, hCb⟩ := gauss_div_bump_deriv (E := E)
  have hα' (k : ℕ) (x : E) : ‖fderiv ℝ (α k) x‖ ≤ C := by
    have H := (((gauss_div_bump (E := E)).contDiff (n := 1)).differentiable one_ne_zero
      (L k x)).hasFDerivAt.comp x (L k).hasFDerivAt
    change HasFDerivAt (α k) _ x at H
    rw [H.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hCb _) (hL k) (norm_nonneg _) hC).trans_eq (mul_one C))
  have hc (k : ℕ) : HasCompactSupport (F k) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))) ?_
    intro x hx
    by_contra hn
    have hrad : 2 * ((k : ℝ) + 1) < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hl : 2 ≤ dist (L k x) 0 := by
      change 2 ≤ dist (((k : ℝ) + 1)⁻¹ • x) 0
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      exact (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 hrad.le
    exact hx (show α k x • B x = 0 by
      rw [show α k x = 0 from gauss_div_bump.zero_of_le_dist hl, zero_smul])
  have he (x : E) : ∀ᶠ k in atTop, α k =ᶠ[𝓝 x] fun _ => 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hLt : ‖L k x‖ < 1 := by
      change ‖((k : ℝ) + 1)⁻¹ • x‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
        div_lt_one (by positivity : 0 < (k : ℝ) + 1)]
      exact hN.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))
    have HH := (gauss_div_bump (E := E)).eventuallyEq_one_of_mem_ball
      (show L k x ∈ ball (0 : E) (gauss_div_bump (E := E)).rIn by
        simpa only [Metric.mem_ball, dist_zero_right, gauss_div_bump] using hLt)
    exact (L k).continuous.continuousAt.eventually HH
  have he' (x : E) : ∀ᶠ k in atTop, F k =ᶠ[𝓝 x] B := by
    filter_upwards [he x] with k hk
    filter_upwards [hk] with y hy
    change α k y = 1 at hy
    change α k y • B y = B y
    rw [hy, one_smul]
  have hdivc (k : ℕ) (x : E) : gaussDivergence (F k) x =
      α k x * gaussDivergence B x + fderiv ℝ (α k) x (B x) :=
    gauss_divergence_smul (hB.differentiable one_ne_zero x) ((ha k).differentiable one_ne_zero x)
  have hx (k : ℕ) : (∫ x, gaussDivergence (F k) x ∂μ) =
      ∫ x, inner ℝ x (F k x) ∂μ := by
    refine gauss_integral_divergence ((hF k).differentiable one_ne_zero) ?_ ?_ ?_
    · exact (hF k).continuous.integrable_of_hasCompactSupport (hc k)
    · exact ((hF k).continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport ((hc k).fderiv ℝ)
    · exact (continuous_norm.mul (hF k).continuous.norm).integrable_of_hasCompactSupport ((hc k).norm.mul_left)
  have hm (k : ℕ) : AEStronglyMeasurable (gaussDivergence (F k)) μ := by
    change AEStronglyMeasurable (fun x => gaussDivergence (F k) x) μ
    simp_rw [hdivc]
    exact (((ha k).continuous.aestronglyMeasurable.mul hdiv.aestronglyMeasurable).add
      (((ha k).continuous_fderiv one_ne_zero).clm_apply hB.continuous).aestronglyMeasurable)
  have h₁ : Tendsto (fun k => ∫ x, gaussDivergence (F k) x ∂μ) atTop
      (𝓝 (∫ x, gaussDivergence B x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖gaussDivergence B x‖ + C * ‖B x‖) hm (hdiv.norm.add (hi.norm.const_mul C)) ?_ ?_
    · intro k
      filter_upwards with x
      rw [hdivc]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hα₁ k x)
      · exact ((fderiv ℝ (α k) x).le_opNorm (B x)).trans
          (mul_le_mul_of_nonneg_right (hα' k x) (norm_nonneg _))
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ((he' x).mono fun k hk => ?_)
      change gaussDivergence B x = gaussDivergence (F k) x
      unfold gaussDivergence
      rw [hk.fderiv_eq]
  have h₂ : Tendsto (fun k => ∫ x, inner ℝ x (F k x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ x (B x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖inner ℝ x (B x)‖) (fun k => (continuous_id.inner
        (hF k).continuous).aestronglyMeasurable) hpair.norm ?_ ?_
    · intro k
      filter_upwards with x
      rw [show F k x = α k x • B x from rfl, real_inner_smul_right, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα₁ k x)
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((he' x).mono fun k hk =>
        (congrArg (inner ℝ x) hk.eq_of_nhds).symm)
  simp_rw [hx] at h₁
  exact tendsto_nhds_unique h₁ h₂

end KPZ
