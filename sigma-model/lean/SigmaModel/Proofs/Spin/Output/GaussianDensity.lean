module

public import SigmaModel.Defs.Spin.Chart
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The fixed Gaussian reference for SpinOutputRegular

Paper 1, L3297–L3302 and L5212–L5216. Completing the square puts the moving
Gaussian mean into the density before differentiating a measurable source.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ENNReal

namespace SigmaModel.SpinOutput

private theorem quadratic_shift {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℝ} (hP : P.PosDef) (z j : I → ℝ) :
    let m := P *ᵥ j
    Neg.neg ((z - m) ⬝ᵥ (P⁻¹ *ᵥ (z - m))) / 2 =
      -(z ⬝ᵥ (P⁻¹ *ᵥ z)) / 2 + (z ⬝ᵥ j) - (m ⬝ᵥ j) / 2 := by
  intro m
  have hunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hp : P⁻¹ *ᵥ m = j := by
    rw [show m = P *ᵥ j from rfl, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
  have hsym : (P⁻¹)ᵀ = P⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  have hcross : m ⬝ᵥ (P⁻¹ *ᵥ z) = z ⬝ᵥ j := by
    rw [← dotProduct_transpose_mulVec (P⁻¹) z m, hsym, hp]
  rw [mulVec_sub, hp, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]
  ring

private theorem gaussian_shift {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℝ} (hP : P.PosDef) (j : I → ℝ) :
    let m := P *ᵥ j
    Bg.gaussianCoords m P = (Bg.gaussianCoords 0 P).withDensity
      (fun z => ENNReal.ofReal (Real.exp (z ⬝ᵥ j - (m ⬝ᵥ j) / 2))) := by
  intro m
  let c : ℝ := (Real.sqrt P.det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  rw [Bg.GaussianDensity.proof m P hP, Bg.GaussianDensity.proof 0 P hP]
  simp only [sub_zero]
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 2
  rw [quadratic_shift hP z j]
  dsimp only [m]
  ring

/-- Reweight the centered law by the linear source and the reduced potential. -/
theorem chart_predict_centered {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix I I ℝ) (hP : P.PosDef) (j : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → E) (a : ℝ) :
    let ρ := fun z => Real.exp (z ⬝ᵥ j - (W z - a))
    spinChartPredict P (P *ᵥ j) W F =
      (∫ z, ρ z ∂Bg.gaussianCoords 0 P)⁻¹ •
        ∫ z, ρ z • F z ∂Bg.gaussianCoords 0 P := by
  intro ρ
  let ν := Bg.gaussianCoords 0 P
  let b := -(P *ᵥ j ⬝ᵥ j) / 2 - a
  let k := fun z => Real.exp (z ⬝ᵥ j - (P *ᵥ j ⬝ᵥ j) / 2)
  have hk : Measurable (fun z => ENNReal.ofReal (k z)) := by
    dsimp only [k, dotProduct]
    fun_prop
  have hk' : ∀ᵐ z ∂ν, ENNReal.ofReal (k z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρ (z) : k z * Real.exp (-W z) = Real.exp b * ρ z := by
    rw [← Real.exp_add, show ρ z = Real.exp (z ⬝ᵥ j - (W z - a)) from rfl, ← Real.exp_add]
    congr 1
    dsimp only [k, b]
    ring
  unfold spinChartPredict spinChartLaw
  rw [gaussian_shift hP j, integral_tilted]
  change (∫ z, (Real.exp (-W z) / ∫ x, Real.exp (-W x) ∂ν.withDensity
    (fun z => ENNReal.ofReal (k z))) • F z ∂ν.withDensity (fun z => ENNReal.ofReal (k z))) = _
  have hk₀ (z) : 0 ≤ k z := Real.exp_nonneg _
  have hz : (∫ z, Real.exp (-W z) ∂ν.withDensity (fun z => ENNReal.ofReal (k z))) =
      Real.exp b * ∫ z, ρ z ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hk hk']
    simp only [ENNReal.toReal_ofReal (hk₀ _), smul_eq_mul, hρ, integral_const_mul]
  rw [hz, integral_withDensity_eq_integral_toReal_smul hk hk', ← integral_smul]
  congr 1 with z
  simp only [ENNReal.toReal_ofReal (hk₀ _), ← mul_smul]
  congr 1
  let Z := ∫ z, ρ z ∂ν
  change k z * (Real.exp (-W z) / (Real.exp b * Z)) = Z⁻¹ * ρ z
  rw [← mul_div_assoc, hρ, mul_div_mul_left _ _ (Real.exp_pos b).ne', div_eq_inv_mul]

/-- An integrable envelope for a linear exponential and its first derivative. -/
theorem integrable_linear_exponential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (a b : ℝ) :
    Integrable (fun z => Real.exp (a + b * ‖z‖) * (1 + ‖z‖)) μ := by
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq μ
  let C := a + (b + 1) ^ 2 / (4 * c)
  have hquad (r : ℝ) : a + (b + 1) * r ≤ C + c * r ^ 2 := by
    have hh : 0 ≤ (2 * c * r - (b + 1)) ^ 2 / (4 * c) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have he : (2 * c * r - (b + 1)) ^ 2 / (4 * c) =
        C + c * r ^ 2 - (a + (b + 1) * r) := by
      dsimp only [C]
      field_simp
      ring
    exact sub_nonneg.mp (he ▸ hh)
  refine (hi.const_mul (Real.exp C)).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (a + b * ‖z‖) * Real.exp ‖z‖ :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp ‖z‖)
        (Real.exp_nonneg _)
    _ = Real.exp (a + (b + 1) * ‖z‖) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (C + c * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (hquad _)
    _ = _ := Real.exp_add _ _

end SigmaModel.SpinOutput
