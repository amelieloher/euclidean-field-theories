module

public import Phi44.Proofs.S1314.Generator.Ito.GaussianFourth
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Centered products of Gaussian coordinates

In the quadratic Itô sum at paper line 4993, each centered coordinate
product has second moment bounded by a constant times the squared mesh.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.Generator.Ito

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem ou_fourth_of_gaussian {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω => X ω ^ 4) P ∧
      (∫ ω, X ω ^ 4 ∂P) = ouGauss4.toReal * (v : ℝ) ^ 2 := by
  have hi : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    simpa only [id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
  refine ⟨hX.integrable_fun_comp hi, ?_⟩
  have hmap := hX.integral_comp (f := fun x => x ^ 4) (by fun_prop)
  simp only [Function.comp_apply] at hmap
  rw [hmap]
  have he := lintegral_enorm_pow_four_gaussianReal v
  have hnon (x : ℝ) : ‖x‖ₑ ^ 4 = ENNReal.ofReal (x ^ 4) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simp_rw [hnon] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)] at he
  have ht := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)] at ht

omit [IsProbabilityMeasure P] in
private theorem ou_gaussian_product_mean [DecidableEq ι] (X : ι → Ω → ℝ) (v : ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    (hInd : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) (i j : ι) :
    (∫ ω, X i ω * X j ω ∂P) = (if i = j then (v : ℝ) else 0) := by
  split_ifs with hij
  · subst j
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x => x) (measurable_id.aemeasurable : AEMeasurable id _),
      integral_id_gaussianReal] at hvar
    simp only [← sq, sub_zero] at *
    exact ((hX i).integral_comp (f := fun x => x ^ 2) (by fun_prop)).trans hvar
  · have hmean : ∫ ω, X i ω ∂P = 0 := (hX i).integral_eq.trans integral_id_gaussianReal
    rw [(hInd i j hij).integral_fun_mul_eq_mul_integral (hX i).aemeasurable.aestronglyMeasurable
      (hX j).aemeasurable.aestronglyMeasurable, hmean, zero_mul]

/-- Jointly independent centered Gaussian coordinates give centered quadratic
innovations with a uniform second-moment bound. -/
public theorem ou_gaussian_centered_product [DecidableEq ι] (X : ι → Ω → ℝ) (v : ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    (hInd : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) (i j : ι) :
    let Y := fun ω => X i ω * X j ω - (if i = j then (v : ℝ) else 0)
    MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      (∫ ω, Y ω ^ 2 ∂P) ≤ (2 * ouGauss4.toReal + 2) * (v : ℝ) ^ 2 := by
  intro Y
  let d := if i = j then (v : ℝ) else 0
  have h4 (k : ι) := ou_fourth_of_gaussian (hX k)
  have hInt : Integrable (fun ω => X i ω ^ 4 + X j ω ^ 4 + 2 * d ^ 2) P :=
    ((h4 i).1.add (h4 j).1).add (integrable_const _)
  have hpt (ω : Ω) : Y ω ^ 2 ≤ X i ω ^ 4 + X j ω ^ 4 + 2 * d ^ 2 := by
    change (X i ω * X j ω - d) ^ 2 ≤ _
    nlinarith only [sq_nonneg (X i ω ^ 2 - X j ω ^ 2), sq_nonneg (X i ω * X j ω + d)]
  have hYm : AEMeasurable Y P := ((hX i).aemeasurable.mul (hX j).aemeasurable).sub_const d
  have hi : Integrable (fun ω => Y ω ^ 2) P :=
    hInt.mono' (hYm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      simpa only [Real.norm_of_nonneg (sq_nonneg (Y ω))] using hpt ω)
  have hm := (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 hi
  have hprod : Integrable (fun ω => X i ω * X j ω) P := by
    have h := (hm.integrable (by norm_num)).add (integrable_const d)
    change Integrable (fun ω => X i ω * X j ω - d + d) P at h
    simpa only [sub_add_cancel] using h
  refine ⟨hm, ?_, ?_⟩
  · change (∫ ω, X i ω * X j ω - d ∂P) = 0
    rw [integral_sub hprod (integrable_const d), ou_gaussian_product_mean X v hX hInd i j]
    simp only [d, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  · have hd : d ^ 2 ≤ (v : ℝ) ^ 2 := by
      dsimp only [d]
      split_ifs
      · exact le_rfl
      · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
    calc
      _ ≤ ∫ ω, X i ω ^ 4 + X j ω ^ 4 + 2 * d ^ 2 ∂P := integral_mono hi hInt hpt
      _ = 2 * (ouGauss4.toReal * (v : ℝ) ^ 2) + 2 * d ^ 2 := by
        have hsum : Integrable (fun ω => X i ω ^ 4 + X j ω ^ 4) P := (h4 i).1.add (h4 j).1
        rw [integral_add hsum (integrable_const _),
          integral_add (h4 i).1 (h4 j).1, (h4 i).2, (h4 j).2]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, two_mul]
      _ ≤ _ := by linarith only [hd]

end Phi44.Proofs.Generator.Ito
