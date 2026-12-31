module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Total variance of a complex test under a kernel (t.grad.project, P2:L3592–3596)

The variance of `φ` under `κ ∘ₘ μ` is the mean of the variances under `κ a` plus the variance
of the conditional mean. The kernel is s-finite and a probability for almost every `a`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.GradProjectionVariance

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- Pythagoras about the mean. -/
theorem integral_norm_sub_sq {ν : Measure Ω} [IsProbabilityMeasure ν] {φ : Ω → ℂ}
    (hφ : MemLp φ 2 ν) (c : ℂ) :
    ∫ x, ‖φ x - c‖ ^ 2 ∂ν =
      (∫ x, ‖φ x - ∫ y, φ y ∂ν‖ ^ 2 ∂ν) + ‖(∫ y, φ y ∂ν) - c‖ ^ 2 := by
  set m := ∫ y, φ y ∂ν with hm
  have hi : Integrable φ ν := hφ.integrable one_le_two
  have h0 : MemLp (fun x => φ x - m) 2 ν := hφ.sub (memLp_const _)
  have h1 : Integrable (fun x => ‖φ x - m‖ ^ 2) ν := h0.norm.integrable_sq
  have h2 : Integrable (fun x => inner ℝ (m - c) (φ x - m)) ν :=
    (h0.integrable one_le_two).const_inner _
  have h3 : ∫ x, inner ℝ (m - c) (φ x - m) ∂ν = 0 := by
    rw [integral_inner (h0.integrable one_le_two), integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, ← hm, sub_self, inner_zero_right]
  have he (x : Ω) : ‖φ x - c‖ ^ 2 =
      ‖φ x - m‖ ^ 2 + 2 * inner ℝ (m - c) (φ x - m) + ‖m - c‖ ^ 2 := by
    have h : φ x - c = (φ x - m) + (m - c) := by ring
    rw [h, norm_add_sq_real, real_inner_comm]
  have h12 : Integrable (fun x => ‖φ x - m‖ ^ 2 + 2 * inner ℝ (m - c) (φ x - m)) ν :=
    h1.add (h2.const_mul 2)
  simp only [he]
  rw [integral_add h12 (integrable_const _), integral_add h1 (h2.const_mul 2),
    integral_const_mul, h3, integral_const, probReal_univ, one_smul]
  ring

/-- Composition with a kernel which is almost surely a probability is a probability. -/
theorem isProbabilityMeasure_comp (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A Ω)
    (hκ : ∀ᵐ a ∂μ, IsProbabilityMeasure (κ a)) : IsProbabilityMeasure (κ ∘ₘ μ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable,
    lintegral_congr_ae (g := fun _ => 1) (hκ.mono fun a ha => ha.measure_univ)]
  simp

theorem integral_comp_eq (μ : Measure A) [SFinite μ] (κ : Kernel A Ω) [IsSFiniteKernel κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ x, f x ∂(κ ∘ₘ μ) = ∫ a, ∫ x, f x ∂κ a ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

theorem integrable_integral_comp (μ : Measure A) [SFinite μ] (κ : Kernel A Ω)
    [IsSFiniteKernel κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    (hf : Integrable f (κ ∘ₘ μ)) : Integrable (fun a => ∫ x, f x ∂κ a) μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  have h := hf.integral_comp
  rwa [Kernel.const_apply] at h

/-- Total variance for a test which is bounded almost surely. -/
theorem variance_comp (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A Ω)
    [IsSFiniteKernel κ] (hκ : ∀ᵐ a ∂μ, IsProbabilityMeasure (κ a)) {φ : Ω → ℂ}
    (hφ : Measurable φ) (M : ℝ) (hM : ∀ᵐ a ∂μ, ∀ᵐ x ∂κ a, ‖φ x‖ ≤ M) :
    (∫ x, φ x ∂(κ ∘ₘ μ)) = (∫ a, ∫ x, φ x ∂κ a ∂μ) ∧
    Integrable (fun a => ∫ x, ‖φ x - ∫ y, φ y ∂κ a‖ ^ 2 ∂κ a) μ ∧
    ∫ x, ‖φ x - ∫ y, φ y ∂(κ ∘ₘ μ)‖ ^ 2 ∂(κ ∘ₘ μ) =
      (∫ a, ∫ x, ‖φ x - ∫ y, φ y ∂κ a‖ ^ 2 ∂κ a ∂μ) +
      ∫ a, ‖(∫ x, φ x ∂κ a) - ∫ b, ∫ x, φ x ∂κ b ∂μ‖ ^ 2 ∂μ := by
  have := isProbabilityMeasure_comp μ κ hκ
  have hae : ∀ᵐ x ∂(κ ∘ₘ μ), ‖φ x‖ ≤ M :=
    Measure.ae_comp_of_ae_ae (measurableSet_le hφ.norm measurable_const) hM
  have hL : MemLp φ 2 (κ ∘ₘ μ) := MemLp.of_bound hφ.aestronglyMeasurable M hae
  have hi : Integrable φ (κ ∘ₘ μ) := hL.integrable one_le_two
  have hmean := integral_comp_eq μ κ hi
  set c := ∫ y, φ y ∂(κ ∘ₘ μ) with hc
  have hg : Integrable (fun x => ‖φ x - c‖ ^ 2) (κ ∘ₘ μ) :=
    (hL.sub (memLp_const c)).norm.integrable_sq
  have hm : Integrable (fun a => ∫ x, φ x ∂κ a) μ := integrable_integral_comp μ κ hi
  have hmb : MemLp (fun a => ∫ x, φ x ∂κ a) 2 μ := by
    refine MemLp.of_bound hm.aestronglyMeasurable M ?_
    filter_upwards [hκ, hM] with a ha hb
    refine (norm_integral_le_of_norm_le_const hb).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hv : Integrable (fun a => ‖(∫ x, φ x ∂κ a) - c‖ ^ 2) μ :=
    (hmb.sub (memLp_const c)).norm.integrable_sq
  have hsplit : (fun a => ∫ x, ‖φ x - c‖ ^ 2 ∂κ a) =ᵐ[μ] fun a =>
      (∫ x, ‖φ x - ∫ y, φ y ∂κ a‖ ^ 2 ∂κ a) + ‖(∫ x, φ x ∂κ a) - c‖ ^ 2 := by
    filter_upwards [hκ, hM] with a ha hb
    exact integral_norm_sub_sq (MemLp.of_bound hφ.aestronglyMeasurable M hb) c
  have hout := integrable_integral_comp μ κ hg
  have hin : Integrable (fun a => ∫ x, ‖φ x - ∫ y, φ y ∂κ a‖ ^ 2 ∂κ a) μ := by
    refine (hout.sub hv).congr (hsplit.mono fun a ha => ?_)
    simp only [Pi.sub_apply, ha, add_sub_cancel_right]
  refine ⟨hmean, hin, ?_⟩
  rw [integral_comp_eq μ κ hg, integral_congr_ae hsplit, integral_add hin hv, ← hmean]

end SigmaModel.GradProjectionVariance

end
