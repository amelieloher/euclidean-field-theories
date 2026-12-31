module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Centered second moments

L3704–L3715 and L3736. Centering under a probability measure contracts
the squared norm. This estimate also controls the difference of mixed
covariances under a change of one or both tests.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

private theorem inner_integrable {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X)
    {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

/-- A centered scalar product is the difference of the ordinary two moments. -/
theorem contracted_covariance_eq {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    spinContractedCovariance μ f g =
      (∫ x, inner ℝ (f x) (g x) ∂μ) - inner ℝ (∫ x, f x ∂μ) (∫ x, g x ∂μ) := by
  let a := ∫ x, f x ∂μ
  let b := ∫ x, g x ∂μ
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have hfg : Integrable (fun x => inner ℝ (f x) (g x)) μ := inner_integrable μ hf hg
  have hfb : Integrable (fun x => inner ℝ (f x) b) μ :=
    ((innerSL ℝ b).integrable_comp hfi).congr (ae_of_all _ fun x => real_inner_comm _ _)
  have hag : Integrable (fun x => inner ℝ a (g x)) μ := (innerSL ℝ a).integrable_comp hgi
  have hfbm : (∫ x, inner ℝ (f x) b ∂μ) = inner ℝ a b := by
    calc
      _ = ∫ x, inner ℝ b (f x) ∂μ := integral_congr_ae
        (ae_of_all _ fun _ => real_inner_comm _ _)
      _ = inner ℝ b a := (innerSL ℝ b).integral_comp_comm hfi
      _ = _ := real_inner_comm _ _
  have hagm : (∫ x, inner ℝ a (g x) ∂μ) = inner ℝ a b :=
    (innerSL ℝ a).integral_comp_comm hgi
  unfold spinContractedCovariance
  change (∫ x, inner ℝ (f x - a) (g x - b) ∂μ) = _
  simp_rw [inner_sub_left, inner_sub_right]
  have h₁ : Integrable (fun x => inner ℝ (f x) (g x) - inner ℝ (f x) b) μ :=
    hfg.sub hfb
  have h₂ : Integrable (fun x => inner ℝ a (g x) - inner ℝ a b) μ :=
    hag.sub (integrable_const _)
  rw [integral_sub h₁ h₂,
    integral_sub hfg hfb, integral_sub hag (integrable_const _),
    integral_const, probReal_univ, one_smul, hfbm, hagm]
  change _ = (∫ x, inner ℝ (f x) (g x) ∂μ) - inner ℝ a b
  ring

/-- Centering is an L² contraction in its squared integral form. -/
theorem centered_second_le {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := contracted_covariance_eq μ f f hf hf
  unfold spinContractedCovariance at h
  simp only [real_inner_self_eq_norm_sq] at h
  linarith [sq_nonneg ‖∫ y, f y ∂μ‖]

/-- Covariance is bounded by the product of uncentered L² norms. -/
theorem contracted_covariance_le {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |spinContractedCovariance μ f g| ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let F := fun x => f x - ∫ y, f y ∂μ
  let G := fun x => g x - ∫ y, g y ∂μ
  have hF : MemLp F 2 μ := hf.sub (memLp_const _)
  have hG : MemLp G 2 μ := hg.sub (memLp_const _)
  have hprod := inner_integrable μ hF hG
  have hnorm := hF.norm.integrable_mul hG.norm
  change |∫ x, inner ℝ (F x) (G x) ∂μ| ≤ _
  refine abs_integral_le_integral_abs.trans ((integral_mono hprod.abs hnorm
    (fun x => abs_real_inner_le_norm (F x) (G x))).trans ?_)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all μ fun x => norm_nonneg (F x)) (ae_of_all μ fun x => norm_nonneg (G x))
    (by simpa using hF.norm) (by simpa using hG.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (centered_second_le μ f hf))
    (Real.sqrt_le_sqrt (centered_second_le μ g hg)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Bilinearity gives the error when both observables are replaced. -/
theorem contracted_covariance_sub {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g F G : X → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    spinContractedCovariance μ f g - spinContractedCovariance μ F G =
      spinContractedCovariance μ (f-F) g + spinContractedCovariance μ F (g-G) := by
  rw [contracted_covariance_eq μ f g hf hg,
    contracted_covariance_eq μ F G hF hG,
    contracted_covariance_eq μ (f-F) g (hf.sub hF) hg,
    contracted_covariance_eq μ F (g-G) hF (hg.sub hG)]
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
  have h₁ : Integrable (fun x => inner ℝ (f x) (g x)) μ := inner_integrable μ hf hg
  have h₂ : Integrable (fun x => inner ℝ (F x) (g x)) μ := inner_integrable μ hF hg
  have h₃ : Integrable (fun x => inner ℝ (F x) (G x)) μ := inner_integrable μ hF hG
  rw [integral_sub h₁ h₂, integral_sub h₂ h₃, integral_sub (hf.integrable (by norm_num))
    (hF.integrable (by norm_num)), integral_sub (hg.integrable (by norm_num))
    (hG.integrable (by norm_num)), inner_sub_left, inner_sub_right]
  ring

end SigmaModel.SpinCovarianceProof
