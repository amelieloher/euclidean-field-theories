module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Phi44.Proofs.S7.Entry.Gaussian

/-!
# Differentiating a quadratic tilt of a Gaussian law

Use a local Gaussian exponential-square majorant to differentiate the
numerator and normalizer. This is the differentiation underlying the
Gaussian integration by parts formula at paper line 2072.
-/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι]

@[expose] public noncomputable def stepA_quadCLM (X : ι → ℝ) : (ι → ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (-(X i * X j) / 2) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i))

private theorem stepA_quadCLM_apply (X : ι → ℝ) (A : (ι → ι → ℝ)) :
    stepA_quadCLM X A = -(X ⬝ᵥ (A *ᵥ X)) / 2 := by
  simp only [stepA_quadCLM, dotProduct, mulVec, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem stepA_quadCLM_norm (X : ι → ℝ) :
    ‖stepA_quadCLM X‖ ≤ (Fintype.card ι : ℝ)^2 * ‖X‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  simp only [stepA_quadCLM, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  suffices hh : ‖∑ i, ∑ j, -(X i * X j) / 2 * A i j‖ ≤ ∑ _ : ι, ∑ _ : ι, ‖X‖^2 * ‖A‖ by
    refine hh.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]
    ring
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  · calc
      _ = ‖X i‖ * ‖X j‖ / 2 * ‖A i j‖ := by
        simp only [norm_mul, norm_div, norm_neg, show ‖(2 : ℝ)‖ = 2 from Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖X‖^2 * ‖A‖ := by
        have h₁ := mul_le_mul (norm_le_pi_norm X i) (norm_le_pi_norm X j) (norm_nonneg _) (norm_nonneg _)
        have h₂ : ‖A i j‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
        refine mul_le_mul ?_ h₂ (norm_nonneg _) (sq_nonneg _)
        nlinarith only [h₁, norm_nonneg (X i), norm_nonneg (X j), mul_nonneg (norm_nonneg (X i)) (norm_nonneg (X j))]

/-- The unconstrained matrix derivative of the unnormalized tilt at zero.
The test grows at most exponentially in the field norm. -/
public theorem stepA_gaussian_tilt_deriv (μ : Measure (ι → ℝ)) [IsGaussian μ]
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) {B a : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖)) :
    HasFDerivAt (fun D : (ι → ι → ℝ) => ∫ x, Real.exp (-(x ⬝ᵥ (D *ᵥ x)) / 2) * F x ∂μ)
      (∫ x, F x • stepA_quadCLM x ∂μ) 0 ∧
      Integrable (fun x => F x • stepA_quadCLM x) μ ∧ Integrable F μ := by
  obtain ⟨β, hβ, hβI⟩ := IsGaussian.exists_integrable_exp_sq μ
  let K : ℝ := (Fintype.card ι : ℝ)^2
  let δ : ℝ := β / (4 * (K + 1))
  have hK : 0 ≤ K := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : K * δ ≤ β / 4 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * (K + 1))).mpr
    nlinarith only [hβ]
  let L := stepA_quadCLM (ι := ι)
  have hL : Continuous L := by
    unfold L stepA_quadCLM
    fun_prop
  let G (D : (ι → ι → ℝ)) (x : ι → ℝ) := Real.exp (L x D) * F x
  let G' (D : (ι → ι → ℝ)) (x : ι → ℝ) := (Real.exp (L x D) * F x) • L x
  have hdiff (x : ι → ℝ) (D : (ι → ι → ℝ)) :
      HasFDerivAt (fun M => G M x) (G' D x) D := by
    convert ((L x).hasFDerivAt.exp.mul_const (F x)) using 1
    simp only [G', mul_comm, mul_smul]
  have hsq (x : ι → ℝ) : a * ‖x‖ ≤ β / 4 * ‖x‖^2 + a^2 / β := by
    rw [add_comm, ← sub_le_iff_le_add]
    apply (le_div_iff₀ hβ).mpr
    nlinarith only [sq_nonneg (β * ‖x‖ - 2 * a)]
  have hFi : Integrable F μ := by
    refine (hβI.const_mul (B * Real.exp (a^2 / β))).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun x => (hbound x).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    nlinarith only [hsq x, mul_nonneg hβ.le (sq_nonneg ‖x‖)]
  have hb (x : ι → ℝ) (D : (ι → ι → ℝ)) (hD : D ∈ Metric.ball 0 δ) :
      ‖G' D x‖ ≤ (B * K * (2 / β) * Real.exp (a^2 / β)) * Real.exp (β * ‖x‖^2) := by
    have hDn : ‖D‖ ≤ δ := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hD)
    have hLx := stepA_quadCLM_norm x
    have hLD : L x D ≤ β / 4 * ‖x‖^2 := by
      calc
        _ ≤ ‖L x‖ * ‖D‖ := (le_abs_self _).trans ((L x).le_opNorm D)
        _ ≤ (K * ‖x‖^2) * δ :=
          mul_le_mul hLx hDn (norm_nonneg _) (mul_nonneg hK (sq_nonneg _))
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right hδK (sq_nonneg _)
    have hpoly : ‖x‖^2 ≤ (2 / β) * Real.exp (β / 2 * ‖x‖^2) := by
      have h := Real.add_one_le_exp (β / 2 * ‖x‖^2)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hβ).mpr
      linarith only [h]
    dsimp only [G']
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (Real.exp (β / 4 * ‖x‖^2) * (B * Real.exp (a * ‖x‖))) * (K * ‖x‖^2) := by
        exact mul_le_mul
          (mul_le_mul (Real.exp_le_exp.mpr hLD) (hbound x) (norm_nonneg _)
            (Real.exp_nonneg _)) hLx (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show (B * K * (2 / β) * Real.exp (a^2 / β)) * Real.exp (β * ‖x‖^2) =
            (Real.exp (β / 4 * ‖x‖^2) * (B * Real.exp (β / 4 * ‖x‖^2 + a^2 / β))) *
              (K * ((2 / β) * Real.exp (β / 2 * ‖x‖^2))) by
          simp only [Real.exp_add]
          rw [show β * ‖x‖^2 = (β / 4 * ‖x‖^2 + β / 4 * ‖x‖^2) + β / 2 * ‖x‖^2 by ring,
            Real.exp_add, Real.exp_add]
          ring]
        gcongr
        exact hsq x
  have hresult : HasFDerivAt (fun D => ∫ x, G D x ∂μ) (∫ x, G' 0 x ∂μ) 0 :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hδ)
      (Eventually.of_forall fun D => (show Continuous (G D) by unfold G; fun_prop).aestronglyMeasurable)
      (by simpa only [G, map_zero, Real.exp_zero, one_mul] using hFi)
      ((show Continuous (G' 0) by unfold G'; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall hb) (hβI.const_mul _) (Eventually.of_forall fun x D _ => hdiff x D)
  have hD0 : ∀ x : ι → ℝ, stepA_quadCLM x 0 = 0 := fun x => map_zero (stepA_quadCLM x)
  have hres : (∫ x, G' 0 x ∂μ) = ∫ x, F x • L x ∂μ := by
    simp only [G', L, hD0, Real.exp_zero, one_mul]
  rw [hres] at hresult
  refine ⟨by simpa only [G, L, stepA_quadCLM_apply] using hresult, ?_, hFi⟩
  apply (hβI.const_mul (B * K * (2 / β) * Real.exp (a^2 / β))).mono' ((show Continuous (fun x => F x • L x) from continuous_smul.comp (hF.prodMk hL)).aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  simpa only [G', L, hD0, Real.exp_zero, one_mul, Pi.smul_apply] using hb x 0 (Metric.mem_ball_self hδ)

section Normalize

variable [DecidableEq ι]

private theorem stepA_gaussian_density_integral {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    ∃ c > (0 : ℝ), ∀ F : (ι → ℝ) → ℝ, (∫ x, F x ∂(multivariateGaussian 0 C).map WithLp.ofLp) =
      ∫ x, (c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2)) * F x := by
  obtain ⟨c, hc, hμ⟩ := Entry.gaussian_density hC
  refine ⟨c, hc, fun F => ?_⟩
  rw [hμ, integral_withDensity_eq_integral_toReal_smul]
  · have hc' (x : ι → ℝ) : 0 ≤ c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2) :=
      mul_nonneg hc.le (Real.exp_nonneg _)
    simp only [ENNReal.toReal_ofReal (hc' _), smul_eq_mul]
  · simp only [dotProduct, mulVec]
    fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- The probability normalization is the ratio of the two tilted
integrals at the original covariance. -/
public theorem stepA_gaussian_tilt_ratio {C D : Matrix ι ι ℝ} (hC : C.PosDef) (hD : D.PosDef)
    (F : (ι → ℝ) → ℝ) :
    let μ := (multivariateGaussian 0 C).map WithLp.ofLp
    let W (x : ι → ℝ) := Real.exp (stepA_quadCLM x (D⁻¹ - C⁻¹))
    (∫ x, F x ∂(multivariateGaussian 0 D).map WithLp.ofLp) =
      (∫ x, W x * F x ∂μ) / ∫ x, W x ∂μ := by
  intro μ W
  obtain ⟨c, hc, hci⟩ := stepA_gaussian_density_integral hC
  obtain ⟨d, hd, hdi⟩ := stepA_gaussian_density_integral hD
  have he (x : ι → ℝ) :
      (c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2)) * W x =
        (c / d) * (d * Real.exp (-(x ⬝ᵥ (D⁻¹ *ᵥ x)) / 2)) := by
    let dInv : ι → ι → ℝ := (D⁻¹ : Matrix ι ι ℝ)
    let cInv : ι → ι → ℝ := (C⁻¹ : Matrix ι ι ℝ)
    have hW : W x = Real.exp (stepA_quadCLM x (dInv - cInv)) := by
      unfold W
      congr 2
    rw [hW, map_sub, stepA_quadCLM_apply, stepA_quadCLM_apply, mul_assoc, ← Real.exp_add]
    change c * Real.exp (-(x ⬝ᵥ C⁻¹ *ᵥ x) / 2 + (-(x ⬝ᵥ D⁻¹ *ᵥ x) / 2 - -(x ⬝ᵥ C⁻¹ *ᵥ x) / 2)) =
      (c / d) * (d * Real.exp (-(x ⬝ᵥ D⁻¹ *ᵥ x) / 2))
    rw [show -(x ⬝ᵥ C⁻¹ *ᵥ x) / 2 + (-(x ⬝ᵥ D⁻¹ *ᵥ x) / 2 - -(x ⬝ᵥ C⁻¹ *ᵥ x) / 2) =
        -(x ⬝ᵥ D⁻¹ *ᵥ x) / 2 by ring]
    field_simp
  have hnum : (∫ x, W x * F x ∂μ) = (c / d) * ∫ x, F x ∂(multivariateGaussian 0 D).map WithLp.ofLp := by
    rw [hci, hdi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← mul_assoc, he, mul_assoc])
  have hden : (∫ x, W x ∂μ) = c / d := by
    have h₁ : IsProbabilityMeasure ((multivariateGaussian 0 D).map WithLp.ofLp) :=
      inferInstance
    rw [hci, integral_congr_ae (ae_of_all _ he), integral_const_mul]
    have hn := hdi (fun _ => 1)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using
      congrArg (fun z : ℝ => (c / d) * z) hn.symm
  rw [hnum, hden]
  field_simp

/-- For an exponentially bounded observable, differentiation of a
Gaussian expectation inserts the centered quadratic precision derivative. -/
public theorem stepA_gaussian_precision_deriv {C : ℝ → Matrix ι ι ℝ} {ν : ℝ}
    (hC : ∀ᶠ u in 𝓝 ν, (C u).PosDef) {A' : ι → ι → ℝ}
    (hA : HasDerivAt (fun u => ((C u)⁻¹ : Matrix ι ι ℝ) : ℝ → ι → ι → ℝ) A' ν)
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) {B a : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖)) :
    let μ := (multivariateGaussian 0 (C ν)).map WithLp.ofLp
    HasDerivAt (fun u => ∫ x, F x ∂(multivariateGaussian 0 (C u)).map WithLp.ofLp)
      ((∫ x, F x * stepA_quadCLM x A' ∂μ) -
        (∫ x, F x ∂μ) * ∫ x, stepA_quadCLM x A' ∂μ) ν := by
  intro μ
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have hμ : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 (C ν)).map e)
    infer_instance
  have hμ₁ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let P (u : ℝ) : ι → ι → ℝ := ((C u)⁻¹ : Matrix ι ι ℝ)
  let Δ := fun u => P u - P ν
  let f (D : ι → ι → ℝ) := ∫ x, Real.exp (stepA_quadCLM x D) * F x ∂μ
  let g (D : ι → ι → ℝ) := ∫ x, Real.exp (stepA_quadCLM x D) ∂μ
  have hΔ : HasDerivAt Δ A' ν := hA.sub_const (P ν)
  have h₀ : Δ ν = 0 := sub_self _
  have hone (x : ι → ℝ) : ‖(1 : ℝ)‖ ≤ 1 * Real.exp (0 * ‖x‖) := by simp
  obtain ⟨hf, hfI, _⟩ := stepA_gaussian_tilt_deriv μ hF hB hbound
  obtain ⟨hg, hgI, _⟩ := stepA_gaussian_tilt_deriv μ continuous_const (by norm_num) hone
  rw [show (fun D : ι → ι → ℝ => ∫ x, Real.exp (-(x ⬝ᵥ (D *ᵥ x)) / 2) * F x ∂μ) =
      f by simp only [f, stepA_quadCLM_apply]] at hf
  rw [show (fun D : ι → ι → ℝ => ∫ x, Real.exp (-(x ⬝ᵥ (D *ᵥ x)) / 2) * (1 : ℝ) ∂μ) =
      g by simp only [g, stepA_quadCLM_apply, mul_one]] at hg
  have hf' := hf.comp_hasDerivAt_of_eq ν hΔ h₀.symm
  have hg' := hg.comp_hasDerivAt_of_eq ν hΔ h₀.symm
  rw [ContinuousLinearMap.integral_apply hfI] at hf'
  rw [ContinuousLinearMap.integral_apply hgI] at hg'
  simp only [_root_.smul_apply, smul_eq_mul] at hf'
  simp only [one_smul] at hg'
  have hgν : (g ∘ Δ) ν = 1 := by simp [h₀, g]
  have hfν : (f ∘ Δ) ν = ∫ x, F x ∂μ := by simp [h₀, f]
  have hCν : (C ν).PosDef := hC.self_of_nhds
  have hder := hf'.div hg' (show (g ∘ Δ) ν ≠ 0 by rw [hgν]; norm_num)
  rw [hgν, hfν, mul_one, one_pow, div_one] at hder
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [hC] with u hu
  change (∫ x, F x ∂(multivariateGaussian 0 (C u)).map WithLp.ofLp) = f (Δ u) / g (Δ u)
  exact stepA_gaussian_tilt_ratio hCν hu F

end Normalize

end Phi44.Proofs
