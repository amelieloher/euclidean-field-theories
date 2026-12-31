module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-! A linear score has a constant, square-integrable weak gradient. -/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.S12Step

theorem weakGrad_linear_score {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i : ι, MemLp (fun φ => (φ i : ℂ)) 2 μ) (a : ι → ℝ) :
    IsWeakGrad μ (fun φ => ∑ i, (a i : ℂ) * (φ i : ℂ)) (fun _ i => (a i : ℂ)) := by
  let L : (ι → ℝ) →L[ℝ] ℂ :=
    ∑ i, a i • Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have he (φ : ι → ℝ) : L φ = ∑ i, (a i : ℂ) * (φ i : ℂ) := by
    simp only [L, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Complex.real_smul]
  have hL : MemLp (fun φ => L φ) 2 μ := by
    simp_rw [he]
    exact memLp_finsetSum _ fun i _ => (hμ i).const_mul _
  have hcoord (i : ι) : L (Pi.single i 1) = (a i : ℂ) := by
    rw [he]
    simp [Pi.single_apply, apply_ite Complex.ofReal, mul_ite]
  rw [← funext he]
  refine ⟨hL, fun _ => memLp_const _, ?_⟩
  intro ψ hs hc i
  have hψ' : Continuous (partialAt ψ i) :=
    ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hc' : HasCompactSupport (partialAt ψ i) := hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  have h₁ : Integrable (fun φ => L φ * ((partialAt ψ i φ : ℝ) : ℂ)) volume :=
    (L.continuous.mul (Complex.continuous_ofReal.comp hψ')).integrable_of_hasCompactSupport
      (hc'.comp_left Complex.ofReal_zero).mul_left
  have h₂ : Integrable (fun φ => (a i : ℂ) * (ψ φ : ℂ)) volume :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hs.continuous)).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero).mul_left
  have h₃ : Integrable (fun φ => L φ * (ψ φ : ℂ)) volume :=
    (L.continuous.mul (Complex.continuous_ofReal.comp hs.continuous)).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero).mul_left
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip)
    (μ := volume) (v := Pi.single i 1) (f := fun φ => L φ) (g := ψ)
  have hsmul (r : ℝ) (z : ℂ) : r • z = z * (r : ℂ) := by rw [Complex.real_smul, mul_comm]
  have hfd (φ : ι → ℝ) : fderiv ℝ (fun φ => L φ) φ (Pi.single i 1) = (a i : ℂ) := by
    rw [L.hasFDerivAt.fderiv, hcoord]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, hsmul, hfd] at h
  exact ⟨h₁, h₂, h h₂ h₁ h₃ (fun φ _ => L.differentiableAt) (fun φ _ => hs.differentiable (by simp) φ)⟩

end Phi44.Proofs.S12Step
