module

public import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

/-!
# Gaussian absolute exponential moments

At paper line 1493 the fourth-derivative comparison uses the moment
of the absolute coordinate at exponent two.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

namespace Phi44.Proofs.Ord24

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem realGaussianAbsExp (m : ℝ) (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (a * |x|)) (gaussianReal m v) ∧
      (∫ x, Real.exp (a * |x|) ∂gaussianReal m v) ≤
        (2 * Real.exp ((v : ℝ) * a ^ 2 / 2)) * Real.exp (a * |m|) := by
  have hpos := integrable_exp_mul_gaussianReal (μ := m) (v := v) a
  have hneg := integrable_exp_mul_gaussianReal (μ := m) (v := v) (-a)
  have hdom (x : ℝ) : Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-a * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi : Integrable (fun x => Real.exp (a * |x|)) (gaussianReal m v) := by
    apply (hpos.add hneg).mono' (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖Real.exp (a * |x|)‖ ≤ Real.exp (a * x) + Real.exp (-a * x)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hdom x
  have hmpos : (∫ x, Real.exp (a * x) ∂gaussianReal m v) =
      Real.exp (m * a + (v : ℝ) * a ^ 2 / 2) := by
    simpa only [mgf, id_eq, mul_comm a m] using congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) a
  have hmneg : (∫ x, Real.exp (-a * x) ∂gaussianReal m v) =
      Real.exp (m * (-a) + (v : ℝ) * a ^ 2 / 2) := by
    simpa only [mgf, id_eq, neg_sq, mul_comm (-a) m] using congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) (-a)
  refine ⟨hi, (integral_mono hi (hpos.add hneg) hdom).trans ?_⟩
  change (∫ x, Real.exp (a * x) + Real.exp (-a * x) ∂gaussianReal m v) ≤ _
  rw [integral_add hpos hneg, hmpos, hmneg, Real.exp_add, Real.exp_add]
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self m) ha)
  have h₂ : Real.exp (m * (-a)) ≤ Real.exp (|m| * a) := by
    rw [mul_neg, ← neg_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs m) ha)
  have he := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Real.exp_nonneg ((v : ℝ) * a ^ 2 / 2))
  rw [← add_mul]
  exact he.trans_eq (by rw [mul_comm |m| a]; ring)

/-- Gaussian moments for the exponent used in the quartic averaging. -/
public theorem gaussianAbsExp (m : X → ℝ) (S : Matrix X X ℝ)
    (hS : S.PosSemidef) (x : X) {a B : ℝ} (ha : 0 ≤ a) (hB : S x x ≤ B) :
    let μ := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
    Integrable (fun z : X → ℝ => Real.exp (a * |z x|)) μ ∧
      (∫ z, Real.exp (a * |z x|) ∂μ) ≤ (2 * Real.exp (B * a ^ 2 / 2)) * Real.exp (a * |m x|) := by
  let ν := multivariateGaussian (WithLp.toLp 2 m) S
  let μ := ν.map WithLp.ofLp
  have hoff : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : X => ℝ)).measurable
  have hv : MeasurePreserving (fun z : X → ℝ => z x) μ (gaussianReal (m x) (S x x).toNNReal) := by
    refine ⟨measurable_pi_apply x, ?_⟩
    rw [show μ = ν.map WithLp.ofLp from rfl, Measure.map_map (measurable_pi_apply x) hoff]
    exact (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hS (i := x)).map_eq
  have h := realGaussianAbsExp (m x) (S x x).toNNReal a ha
  dsimp only
  have hg : AEStronglyMeasurable (fun x : ℝ => Real.exp (a * |x|)) (μ.map fun z => z x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  have hi : Integrable (fun z : X → ℝ => Real.exp (a * |z x|)) μ :=
    (integrable_map_measure hg hv.measurable.aemeasurable).mp (hv.map_eq.symm ▸ h.1)
  refine ⟨hi, ?_⟩
  have hcm : (∫ z : X → ℝ, Real.exp (a * |z x|) ∂μ) =
      ∫ y, Real.exp (a * |y|) ∂gaussianReal (m x) (S x x).toNNReal :=
    hv.map_eq ▸ (integral_map hv.measurable.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable).symm
  rw [hcm]
  refine h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [Real.coe_toNNReal _ (hS.diag_nonneg (i := x))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _)) (by norm_num)

end Phi44.Proofs.Ord24
