module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S20.Diagram.Profile
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The dominating function of the diagram `I(s)`

Background for the integral `I(s)` of Lemma 20.12, paper `paper/phi44eps.tex`, lines 9135–9141. The product `v(p₁)v(p₂)v(p₃)`, `v(p) = |p|^{-9/5} e^{-|p|/2}`, is integrable: it is the
geometric mean of the three products `v(p_i)^{3/2} v(p_j)^{3/2}`, and `v^{3/2} = |p|^{-27/10} e^{-3|p|/4}` is integrable on `ℝ³`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerDiagram

private noncomputable def root (x : ℝ) : ℝ := weight x ^ (3 / 2 : ℝ)

private theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg (weight_nonneg hx) _

private theorem root_eq {x : ℝ} (hx : 0 < x) : root x = x ^ (-(27 / 10) : ℝ) * Real.exp (-(3 / 4) * x ^ (1 : ℝ)) := by
  rw [root, weight, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, ← Real.exp_mul, Real.rpow_one]
  congr 2 <;> ring

private theorem integrable_root : Integrable fun q : Space => root ‖q‖ := by
  rw [integrable_fun_norm_addHaar (volume : Measure Space) (f := root)]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(7 / 10)) (p := 1) (b := 3 / 4) (by norm_num) one_pos (by norm_num)).congr_fun (fun x (hx : 0 < x) => ?_)
    measurableSet_Ioi
  have h : x ^ (-(7 / 10) : ℝ) = x ^ 2 * x ^ (-(27 / 10) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [root_eq hx, h, mul_assoc]

/-- A product of three numbers is a geometric mean of the products of two powers. -/
private theorem weight_mul_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    weight x * weight y * weight z ≤ root x * root y + root y * root z + root z * root x := by
  have wx := weight_nonneg hx
  have wy := weight_nonneg hy
  have wz := weight_nonneg hz
  have rx := root_nonneg hx
  have ry := root_nonneg hy
  have rz := root_nonneg hz
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (mul_nonneg rx ry) (mul_nonneg ry rz) (mul_nonneg rz rx) (by norm_num)
  have hr {w : ℝ} (hw : 0 ≤ w) : (w ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) * (w ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) = w := by
    rw [← Real.rpow_mul hw, ← Real.rpow_add_of_nonneg hw (by norm_num) (by norm_num)]
    norm_num
  have e : (root x * root y) ^ (1 / 3 : ℝ) * (root y * root z) ^ (1 / 3 : ℝ) * (root z * root x) ^ (1 / 3 : ℝ) = weight x * weight y * weight z := by
    rw [Real.mul_rpow rx ry, Real.mul_rpow ry rz, Real.mul_rpow rz rx]
    calc _ = (root x ^ (1 / 3 : ℝ) * root x ^ (1 / 3 : ℝ)) * (root y ^ (1 / 3 : ℝ) * root y ^ (1 / 3 : ℝ)) * (root z ^ (1 / 3 : ℝ) * root z ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [root, root, root, hr wx, hr wy, hr wz]
  rw [e] at h
  linarith [mul_nonneg rx ry, mul_nonneg ry rz, mul_nonneg rz rx]

/-- The dominating function of the diagram. -/
@[expose] noncomputable def majorant (p : Space × Space) : ℝ := weight ‖p.1‖ * weight ‖p.2‖ * weight ‖-p.1 - p.2‖

theorem measurable_weight : Measurable weight := by unfold weight; fun_prop

theorem majorant_nonneg (p : Space × Space) : 0 ≤ majorant p :=
  mul_nonneg (mul_nonneg (weight_nonneg (norm_nonneg _)) (weight_nonneg (norm_nonneg _))) (weight_nonneg (norm_nonneg _))

theorem integrable_majorant : Integrable majorant := by
  have h1 : Integrable fun p : Space × Space => root ‖p.1‖ * root ‖p.2‖ := integrable_root.mul_prod integrable_root
  have h2 : Integrable fun p : Space × Space => root ‖p.2‖ * root ‖-p.1 - p.2‖ := by
    refine (GammaTwo.measurePreserving_cycle.integrable_comp_of_integrable h1).congr (.of_forall fun p => ?_)
    simp only [Function.comp_apply, neg_add']
  have h3 : Integrable fun p : Space × Space => root ‖-p.1 - p.2‖ * root ‖p.1‖ := by
    refine (GammaTwo.measurePreserving_cycle.integrable_comp_of_integrable h2).congr (.of_forall fun p => ?_)
    simp only [Function.comp_apply, neg_add']
    congr 3
    abel
  have hm : Measurable majorant := by
    unfold majorant
    exact ((measurable_weight.comp (by fun_prop)).mul (measurable_weight.comp (by fun_prop))).mul (measurable_weight.comp (by fun_prop))
  refine ((h1.add h2).add h3).mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (majorant_nonneg p)]
  exact weight_mul_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

end Phi44Eps.Proofs.LowerDiagram
