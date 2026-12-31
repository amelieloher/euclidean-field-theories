module

public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The chain rule in the form domain

If `f` is in the form domain (paper, line 5814) and `η` is of class `C¹` with a bounded derivative, then `η(f)` is in the form domain, with the gradient `η'(f) ∂f`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.ResolventForm

open FormDomain

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

omit [Fintype X] [DecidableEq X] in
private theorem memLp_lipschitz [IsFiniteMeasure μ] {η : ℝ → ℝ} {K : ℝ≥0} (hη : LipschitzWith K η) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) : MemLp (fun φ => η (f φ)) 2 μ := by
  have h₁ : LipschitzWith K fun x => η x - η 0 := by simpa using hη.sub (LipschitzWith.const (η 0))
  have h₂ := (h₁.comp_memLp (by simp) hf).add (memLp_const (η 0))
  refine h₂.ae_eq (Eventually.of_forall fun φ => ?_)
  simp

private theorem gradE_comp {η : ℝ → ℝ} (hη : Differentiable ℝ η) {F : (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (φ : X → ℝ) : gradE (fun φ => η (F φ)) φ = deriv η (F φ) • gradE F φ := by
  ext x
  have h : HasFDerivAt (fun φ => η (F φ)) (deriv η (F φ) • fderiv ℝ F φ) φ := (hη (F φ)).hasDerivAt.comp_hasFDerivAt φ (hF φ).hasFDerivAt
  rw [gradE_apply, h.fderiv]
  rfl

theorem HasFormGradient.comp_contDiff [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {C : ℝ≥0} (hC : ∀ x, ‖deriv η x‖₊ ≤ C) {f : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X}
    (h : HasFormGradient μ f V) : HasFormGradient μ (fun φ => η (f φ)) (fun φ => deriv η (f φ) • V φ) := by
  have hd := hη.differentiable one_ne_zero
  have hdc : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hl : LipschitzWith C η := lipschitzWith_of_nnnorm_deriv_le hd hC
  obtain ⟨F, hF₁, hF₂⟩ := h.exists_seq
  obtain ⟨hf, hV, -⟩ := h
  have hFc (n : ℕ) : ContDiff ℝ 1 (F n).1 := (F n).2.1.of_le (by simp)
  have hFm (n : ℕ) : MemLp (F n).1 2 μ := (F n).2.1.continuous.memLp_of_hasCompactSupport (F n).2.2
  have hVm (n : ℕ) : MemLp (gradE (F n).1) 2 μ := (hasFormGradient_testFunction (F n)).choose_spec.choose
  have bound {g : (X → ℝ) → ℝ} {W : (X → ℝ) → EuclideanSpace ℝ X} (hg : AEStronglyMeasurable g μ) (hW : MemLp W 2 μ) : MemLp (fun φ => deriv η (g φ) • W φ) 2 μ :=
    MemLp.of_le_mul (c := C) hW ((hdc.comp_aestronglyMeasurable hg).smul hW.aestronglyMeasurable) (Eventually.of_forall fun φ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  -- a subsequence converges almost everywhere
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hF₁).exists_seq_tendsto_ae
  have hF₁' := hF₁.comp hns.tendsto_atTop
  have hF₂' := hF₂.comp hns.tendsto_atTop
  refine HasFormGradient.of_tendsto (f := fun n φ => η ((F (ns n)).1 φ)) (V := fun n φ => deriv η ((F (ns n)).1 φ) • gradE (F (ns n)).1 φ) (fun n => ?_) (memLp_lipschitz hl hf) (bound hf.aestronglyMeasurable hV) ?_ ?_
  · have e : gradE (fun φ => η ((F (ns n)).1 φ)) = fun φ => deriv η ((F (ns n)).1 φ) • gradE (F (ns n)).1 φ :=
      funext (gradE_comp hd ((hFc _).differentiable one_ne_zero))
    rw [← e]
    exact hasFormGradient_of_locallyLipschitz hμ (hη.comp (hFc _)).locallyLipschitz (memLp_lipschitz hl (hFm _)) (e ▸ bound (hFm _).aestronglyMeasurable (hVm _))
  · have h₁ : Tendsto (fun n => ENNReal.ofReal C * eLpNorm ((F (ns n)).1 - f) 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hF₁' (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) fun n => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((memLp_lipschitz hl (hFm _)).sub (memLp_lipschitz hl hf)).aestronglyMeasurable (Eventually.of_forall fun φ => hl.norm_sub_le _ _) 2
  · have h₁ : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (gradE (F (ns n)).1 - V) 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hF₂' (Or.inr ENNReal.ofReal_ne_top)
    have hdm (n : ℕ) : AEStronglyMeasurable (fun φ => (deriv η ((F (ns n)).1 φ) - deriv η (f φ)) • V φ) μ :=
      ((hdc.comp_aestronglyMeasurable (hFm _).aestronglyMeasurable).sub (hdc.comp_aestronglyMeasurable hf.aestronglyMeasurable)).smul hV.aestronglyMeasurable
    have h₂ : Tendsto (fun n => eLpNorm (fun φ => (deriv η ((F (ns n)).1 φ) - deriv η (f φ)) • V φ) 2 μ) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_dominated (b := fun φ => 2 * C * ‖V φ‖) hdm (hV.norm.const_mul _) (fun n => Eventually.of_forall fun φ => ?_) ?_
      · rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        rw [two_mul]
        exact add_le_add (hC _) (hC _)
      · filter_upwards [hae] with φ hφ
        simpa using (((hdc.tendsto _).comp hφ).sub_const (deriv η (f φ))).smul_const (V φ)
    have h₃ := h₁.add h₂
    rw [add_zero] at h₃
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ => bot_le) fun n => ?_
    have e : ((fun φ => deriv η ((F (ns n)).1 φ) • gradE (F (ns n)).1 φ) - fun φ => deriv η (f φ) • V φ) =
        (fun φ => deriv η ((F (ns n)).1 φ) • (gradE (F (ns n)).1 φ - V φ)) + fun φ => (deriv η ((F (ns n)).1 φ) - deriv η (f φ)) • V φ := by
      funext φ
      simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
      abel
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hdc.comp_aestronglyMeasurable (hFm _).aestronglyMeasurable).smul ((hVm _).sub hV).aestronglyMeasurable) (Eventually.of_forall fun φ => ?_) 2
    change ‖deriv η ((F (ns n)).1 φ) • (gradE (F (ns n)).1 φ - V φ)‖ ≤ C * ‖gradE (F (ns n)).1 φ - V φ‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

end Phi44Eps.Proofs.ResolventForm
