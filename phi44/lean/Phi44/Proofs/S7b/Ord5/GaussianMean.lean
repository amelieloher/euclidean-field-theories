module

public import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

/-!
# Gaussian translation and the growth factor

The Gaussian laws of Step 3 have a covariance independent of the
coarse field. Step 6, paper line 1507, moves the growing factor to
the Gaussian mean using a bound on the diagonal covariance.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A Gaussian with mean `m` is the translate of the centred Gaussian
with the same covariance, here in the field coordinates. -/
public theorem ordFive_gaussian_translate (m : X → ℝ) (S : Matrix X X ℝ) :
    (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp =
      ((multivariateGaussian (0 : EuclideanSpace ℝ X) S).map WithLp.ofLp).map (fun x => m + x) := by
  let L : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ X := (Matrix.toEuclideanCLM (𝕜 := ℝ) : Matrix X X ℝ →
    EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ X) (CFC.sqrt S)
  have hL : Measurable L := L.continuous.measurable
  have hoff : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : X => ℝ)).measurable
  have hm : Measurable (fun x : X → ℝ => m + x) := (continuous_const.add continuous_id).measurable
  have hm' : Measurable (fun x : EuclideanSpace ℝ X => WithLp.toLp 2 m + L x) :=
    (continuous_const.add L.continuous).measurable
  unfold multivariateGaussian
  simp only [zero_add]
  rw [Measure.map_map hoff hm', Measure.map_map hoff hL, Measure.map_map hm (hoff.comp hL)]
  congr 1

private theorem ordFive_real_gaussian_growth (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp |x|) (gaussianReal m v) ∧
      (∫ x, Real.exp |x| ∂gaussianReal m v) ≤ (2 * Real.exp ((v : ℝ) / 2)) * Real.exp |m| := by
  have hpos : Integrable Real.exp (gaussianReal m v) := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := m) (v := v) 1
  have hneg : Integrable (fun x => Real.exp (-x)) (gaussianReal m v) := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := m) (v := v) (-1)
  have hdom (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi : Integrable (fun x => Real.exp |x|) (gaussianReal m v) := by
    apply (hpos.add hneg).mono' (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)] using hdom x
  have hmpos : (∫ x, Real.exp x ∂gaussianReal m v) = Real.exp (m + (v : ℝ) / 2) := by
    simpa only [mgf, id_eq, one_mul, one_pow, mul_one] using
      congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) 1
  have hmneg : (∫ x, Real.exp (-x) ∂gaussianReal m v) = Real.exp (-m + (v : ℝ) / 2) := by
    simpa only [mgf, id_eq, neg_one_mul, mul_neg, neg_sq, one_pow, mul_one] using
      congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) (-1)
  refine ⟨hi, (integral_mono hi (hpos.add hneg) hdom).trans ?_⟩
  change (∫ x, Real.exp x + Real.exp (-x) ∂gaussianReal m v) ≤ _
  rw [integral_add hpos hneg, hmpos, hmneg, Real.exp_add, Real.exp_add]
  rw [show (2 * Real.exp ((v : ℝ) / 2)) * Real.exp |m| = (Real.exp |m| + Real.exp |m|) *
    Real.exp ((v : ℝ) / 2) by ring, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_le_exp.mpr (neg_le_abs _)))
    (Real.exp_nonneg _)

/-- The exponential of the absolute value of a Gaussian coordinate is
integrable and bounded by the same growth factor of the mean field. -/
public theorem ordFive_gaussian_abs_exp (m : X → ℝ) (S : Matrix X X ℝ)
    (hS : S.PosSemidef) (x : X) {B : ℝ} (hB : S x x ≤ B) :
    let μ := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
    Integrable (fun z : X → ℝ => Real.exp |z x|) μ ∧
      (∫ z, Real.exp |z x| ∂μ) ≤ (2 * Real.exp (B / 2)) * Real.exp |m x| := by
  let ν := multivariateGaussian (WithLp.toLp 2 m) S
  let μ := ν.map WithLp.ofLp
  have hoff : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : X => ℝ)).measurable
  have hv : MeasurePreserving (fun z : X → ℝ => z x) μ (gaussianReal (m x) (S x x).toNNReal) := by
    refine ⟨measurable_pi_apply x, ?_⟩
    rw [show μ = ν.map WithLp.ofLp from rfl, Measure.map_map (measurable_pi_apply x) hoff]
    exact (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hS (i := x)).map_eq
  have h := ordFive_real_gaussian_growth (m x) (S x x).toNNReal
  dsimp only
  have hg : AEStronglyMeasurable (fun x : ℝ => Real.exp |x|) (μ.map fun z => z x) :=
    (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
  have hi : Integrable (fun z : X → ℝ => Real.exp |z x|) μ :=
    (integrable_map_measure hg hv.measurable.aemeasurable).mp (hv.map_eq.symm ▸ h.1)
  refine ⟨hi, ?_⟩
  have hcm : (∫ z : X → ℝ, Real.exp |z x| ∂μ) =
      ∫ y, Real.exp |y| ∂gaussianReal (m x) (S x x).toNNReal :=
    hv.map_eq ▸ (integral_map hv.measurable.aemeasurable
      (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable).symm
  rw [hcm]
  refine h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [Real.coe_toNNReal _ (hS.diag_nonneg (i := x))]
  linarith

end Phi44.Proofs
