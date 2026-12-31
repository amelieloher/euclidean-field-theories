module

public import SigmaModel.Proofs.Spin.Output.GaussianDensity
public import SigmaModel.Proofs.Spin.Output.NormalizedIntegral

/-!
# Smoothness of a Gaussian-weighted prediction for SpinOutputRegular

Paper 1, L5212–L5216. Linear growth in the Gaussian coordinate gives an
integrable envelope for the density and the first parameter derivative.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.SpinOutput

/-- A Gaussian average of a bounded test with an exponential change of density is C¹ when
the exponent and its first parameter derivative have a common affine majorant. -/
theorem gaussian_weighted_cOne {P X E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsGaussian μ] (U : Set P) (hU : IsOpen U)
    (V : P → X → ℝ) (hm : ∀ p ∈ U, AEStronglyMeasurable (V p) μ)
    (hs : ∀ z, ContDiffOn ℝ 1 (V · z) U)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ p ∈ U, ∀ z, V p z ≤ A + B * ‖z‖ ∧ ‖fderiv ℝ (V · z) p‖ ≤ A + B * ‖z‖)
    (F : X → E) (hF : AEStronglyMeasurable F μ) {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ z, ‖F z‖ ≤ M) :
    let Z := fun p => ∫ z, Real.exp (V p z) ∂μ
    let N := fun p => ∫ z, Real.exp (V p z) • F z ∂μ
    ContDiffOn ℝ 1 (fun p => (Z p)⁻¹ • N p) U ∧
      ∀ p ∈ U, 0 < Z p ∧ ‖(Z p)⁻¹ • N p‖ ≤ M ∧
        ‖fderiv ℝ (fun x => (Z x)⁻¹ • N x) p‖ ≤
          2 * M * ((Z p)⁻¹ * ∫ z, Real.exp (V p z) * (A + B * ‖z‖) ∂μ) := by
  intro Z N
  let ρ := fun p z => Real.exp (V p z)
  let C := 1 + A + B
  let envelope := fun z : X => C * (Real.exp (A + B * ‖z‖) * (1 + ‖z‖))
  have henv : Integrable envelope μ := (integrable_linear_exponential μ A B).const_mul C
  have hρm (p : P) (hp : p ∈ U) : AEStronglyMeasurable (ρ p) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hm p hp)
  have hρs (z : X) : ContDiffOn ℝ 1 (ρ · z) U := (hs z).exp
  have henv_le (p : P) (hp : p ∈ U) (z : X) :
      0 < ρ p z ∧ ρ p z ≤ envelope z ∧ ‖fderiv ℝ (ρ · z) p‖ ≤ envelope z := by
    
    have hρ : ρ p z ≤ Real.exp (A + B * ‖z‖) := Real.exp_le_exp.mpr (hb p hp z).1
    refine ⟨Real.exp_pos _, ?_, ?_⟩
    · exact hρ.trans (by
        change Real.exp (A + B * ‖z‖) ≤ C * (Real.exp (A + B * ‖z‖) * (1 + ‖z‖))
        rw [← mul_left_comm]
        apply le_mul_of_one_le_right (Real.exp_nonneg _)
        change 1 ≤ (1 + A + B) * (1 + ‖z‖)
        nlinarith [norm_nonneg z, mul_nonneg hA (norm_nonneg z), mul_nonneg hB (norm_nonneg z)])
    · have hdiff : DifferentiableAt ℝ (V · z) p :=
        ((hs z).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
      rw [hdiff.hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp (A + B * ‖z‖) * (A + B * ‖z‖) :=
          mul_le_mul hρ (hb p hp z).2 (norm_nonneg _) (Real.exp_nonneg _)
        _ ≤ envelope z := by
          dsimp only [envelope]
          rw [← mul_left_comm]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          dsimp only [C]
          nlinarith [norm_nonneg z]

  obtain ⟨hQ, hval⟩ := normalized_integral_cOne μ U hU ρ envelope henv hρm hρs
    henv_le F hF hFbound
  refine ⟨hQ, fun p hp => ⟨(hval p hp).1, (hval p hp).2, ?_⟩⟩
  have hgrad := normalized_integral_derivative_le μ U hU ρ envelope henv hρm hρs
    henv_le F hF hM hFbound p hp (hval p hp).1 (hval p hp).2
  refine hgrad.trans ?_
  have hpt (z : X) : ‖fderiv ℝ (ρ · z) p‖ ≤ ρ p z * (A + B * ‖z‖) := by
    have hd := ((hs z).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    rw [hd.hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb p hp z).2 (Real.exp_nonneg _)
  have hi : Integrable (fun z => ρ p z * (A + B * ‖z‖)) μ := by
    refine henv.mono' ((hρm p hp).mul (by fun_prop)) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have he : ρ p z ≤ Real.exp (A + B * ‖z‖) := Real.exp_le_exp.mpr (hb p hp z).1
    calc
      _ ≤ Real.exp (A + B * ‖z‖) * (A + B * ‖z‖) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ envelope z := by
        dsimp only [envelope]
        rw [← mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by dsimp only [C]; nlinarith [norm_nonneg z])
          (Real.exp_nonneg _)
  have hj : Integrable (fun z => ‖fderiv ℝ (ρ · z) p‖) μ :=
    (integral_jet μ U hU ρ envelope henv hρm hρs (fun w hw z => by
      rw [Real.norm_of_nonneg (henv_le w hw z).1.le]
      exact (henv_le w hw z).2)).2 p hp |>.1.norm
  have hmono := integral_mono hj hi hpt
  calc
    _ ≤ 2 * M * (Z p)⁻¹ * ∫ z, ρ p z * (A + B * ‖z‖) ∂μ :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = _ := by ring

end SigmaModel.SpinOutput
