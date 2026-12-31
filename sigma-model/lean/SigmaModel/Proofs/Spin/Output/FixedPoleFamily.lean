module

public import SigmaModel.Proofs.Spin.Output.DensityRegularity
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# The frozen-pole family for SpinOutputRegular

Paper 1, L3300–L3302 and L5212–L5216. The Gaussian mean enters as a linear
exponential in the density, so the source is independent of the parameter.
-/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace SigmaModel.SpinOutput

noncomputable section

private def sampleDual {I : Type} [Fintype I] (z : I → ℝ) :
    (I → ℝ) →L[ℝ] ℝ := ∑ i, z i • ContinuousLinearMap.proj i

private theorem sampleDual_apply {I : Type} [Fintype I] (z a : I → ℝ) :
    sampleDual z a = z ⬝ᵥ a := by
  simp [sampleDual, dotProduct]

private theorem sampleDual_norm {I : Type} [Fintype I] (z : I → ℝ) :
    ‖sampleDual z‖ ≤ (Fintype.card I : ℝ) * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [sampleDual_apply, dotProduct]
  calc
    _ ≤ ∑ i, ‖z i * a i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖z‖ * ‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm z i) (norm_le_pi_norm a i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- C¹ regularity of the pinned prediction on a bounded open set of output parameters. -/
theorem fixedPole_family_cOne {I E : Type} {P : Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Matrix I I ℝ) (hC : C.PosDef) (J : P →L[ℝ] (I → ℝ))
    (U : Set P) (hU : IsOpen U) (W : P → (I → ℝ) → ℝ)
    (hwm : ∀ w ∈ U, Measurable (W w)) (hws : ∀ z, ContDiffOn ℝ 1 (W · z) U)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ w ∈ U, ∀ z, ‖w‖ ≤ B ∧ |W w z| ≤ A ∧ ‖fderiv ℝ (W · z) w‖ ≤ A)
    (F : (I → ℝ) → E) (hF : StronglyMeasurable F) {M : ℝ}
    (hM : 0 ≤ M) (hFbound : ∀ z, ‖F z‖ ≤ M) :
    let Q := fun w => spinChartPredict C (C *ᵥ J w) (W w) F
    ContDiffOn ℝ 1 Q U ∧ ∀ w ∈ U, ‖Q w‖ ≤ M ∧
      ‖fderiv ℝ Q w‖ ≤ 2 * M * spinChartPredict C (C *ᵥ J w) (W w)
        (fun z => A + ((1 + B) * (Fintype.card I : ℝ) * ‖J‖) * ‖z‖) := by
  intro Q
  let V := fun w z => z ⬝ᵥ J w - W w z
  let b := (1 + B) * (Fintype.card I : ℝ) * ‖J‖
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hv (w : P) (hw : w ∈ U) : Measurable (V w) := by
    exact (show Measurable (fun z => z ⬝ᵥ J w) by unfold dotProduct; fun_prop).sub (hwm w hw)
  have hs (z : I → ℝ) : ContDiffOn ℝ 1 (V · z) U := by
    simp only [V, ← sampleDual_apply]
    exact ((sampleDual z).comp J).contDiff.contDiffOn.sub (hws z)
  let ν := Bg.gaussianCoords 0 C
  have hF' : AEStronglyMeasurable F ν := hF.aestronglyMeasurable
  have henv : ∀ w ∈ U, ∀ z, V w z ≤ A + b * ‖z‖ ∧
      ‖fderiv ℝ (V · z) w‖ ≤ A + b * ‖z‖ := by
    intro w hw z
    have hJ := J.le_opNorm w
    have hd := sampleDual_norm z
    have hnorm : ‖(sampleDual z).comp J‖ ≤
        (Fintype.card I : ℝ) * ‖z‖ * ‖J‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    refine ⟨?_, ?_⟩
    · have hpoint := ((sampleDual z).comp J).le_opNorm w
      rw [ContinuousLinearMap.comp_apply, sampleDual_apply] at hpoint
      have hpoint' : ‖z ⬝ᵥ J w‖ ≤ ((Fintype.card I : ℝ) * ‖z‖ * ‖J‖) * B :=
        hpoint.trans (mul_le_mul hnorm (hb w hw z).1 (norm_nonneg _) (by positivity))
      have hcoef : ((Fintype.card I : ℝ) * ‖z‖ * ‖J‖) * B ≤ b * ‖z‖ := by
        dsimp only [b]
        calc
          _ = (B * (Fintype.card I : ℝ) * ‖J‖) * ‖z‖ := by ring
          _ ≤ _ := by gcongr; linarith
      have hW := (neg_le_abs (W w z)).trans (hb w hw z).2.1
      have hdot := (le_abs_self _).trans (hpoint'.trans hcoef)
      change z ⬝ᵥ J w - W w z ≤ _
      linarith only [hW, hdot]
    · have hW := ((hws z).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
      have he : HasFDerivAt (V · z) ((sampleDual z).comp J - fderiv ℝ (W · z) w) w := by
        have h := ((sampleDual z).comp J).hasFDerivAt.sub hW.hasFDerivAt
        apply h.congr_of_eventuallyEq
        exact Filter.Eventually.of_forall fun x => by
          change z ⬝ᵥ J x - W x z = sampleDual z (J x) - W x z
          rw [sampleDual_apply]
      rw [he.fderiv]
      have hcoef : (Fintype.card I : ℝ) * ‖z‖ * ‖J‖ ≤ b * ‖z‖ := by
        dsimp only [b]
        calc
          _ = (1 * (Fintype.card I : ℝ) * ‖J‖) * ‖z‖ := by ring
          _ ≤ _ := by gcongr; linarith
      exact (norm_sub_le _ _).trans (by
        have := hnorm.trans hcoef
        linarith only [this, (hb w hw z).2.2])

  obtain ⟨hi, hnorm⟩ := gaussian_weighted_cOne ν U hU V
    (fun w hw => (hv w hw).aestronglyMeasurable) hs hA hb₀ henv F hF' hM hFbound
  have he (w : P) : Q w = ((∫ z, Real.exp (V w z) ∂ν)⁻¹ •
      ∫ z, Real.exp (V w z) • F z ∂ν) := by
    simpa only [Q, V, sub_zero] using chart_predict_centered C hC (J w) (W w) F 0
  refine ⟨hi.congr (fun w _ => he w), fun w hw => ⟨?_, ?_⟩⟩
  · rw [he]
    exact (hnorm w hw).2.1
  · have hlocal : Q =ᶠ[nhds w] (fun x => ((∫ z, Real.exp (V x z) ∂ν)⁻¹ •
        ∫ z, Real.exp (V x z) • F z ∂ν)) := Filter.Eventually.of_forall he
    rw [hlocal.fderiv_eq]
    have he' : spinChartPredict C (C *ᵥ J w) (W w) (fun z => A + b * ‖z‖) =
        (∫ z, Real.exp (V w z) ∂ν)⁻¹ * ∫ z, Real.exp (V w z) * (A + b * ‖z‖) ∂ν := by
      simpa only [V, sub_zero, smul_eq_mul] using
        chart_predict_centered C hC (J w) (W w) (fun z => A + b * ‖z‖) 0
    change _ ≤ 2 * M * spinChartPredict C (C *ᵥ J w) (W w) (fun z => A + b * ‖z‖)
    rw [he']
    exact (hnorm w hw).2.2

end

end SigmaModel.SpinOutput
