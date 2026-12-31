module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Statements.Sec05.Gauss
import KPZ.Proofs.Foundations.Split.Density
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
The Euclidean configuration space for the differential identities in Lemma 5.5.
Coordinate differentiation on the original product is converted to the Euclidean gradient.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace KPZ

/-- Configuration space with the Euclidean product norm. -/
public abbrev GaussianConfigSpace (n : ℕ) := PiLp 2 (fun _ : Fin n => Plane)

/-- The configuration measure in the statement is the standard Euclidean Gaussian. -/
public theorem gauss_config_toLp (n : ℕ) :
    (stdGaussianConfig n).map (toLp 2) = stdGaussian (GaussianConfigSpace n) := by
  simp only [stdGaussianConfig, KPZ.heatKernel_one_withDensity]
  apply Measure.ext_of_charFun
  ext t
  have ht := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => Plane) t
  rw [charFun_pi, charFun_stdGaussian]
  simp only [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  norm_cast
  rw [ht, ← Finset.sum_div, Finset.sum_neg_distrib]

private theorem gauss_update_eq_add_single {n : ℕ} (X : GaussianConfigSpace n)
    (i : Fin n) (y : Plane) :
    toLp 2 (Function.update (ofLp X) i y) = X + PiLp.single 2 i (y - X i) := by
  classical
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, PiLp.add_apply, PiLp.single_eq_same]
    abel
  · simp only [Function.update_of_ne h, PiLp.add_apply,
      PiLp.single_eq_of_ne 2 h, add_zero]

private theorem gauss_inner_single {n : ℕ} (X : GaussianConfigSpace n) (i : Fin n)
    (y : Plane) : inner ℝ X (PiLp.single 2 i y) = inner ℝ (X i) y := by
  classical
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_single i ?_ ?_ |>.trans ?_
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, inner_zero_right]
  · simp
  · rw [PiLp.single_eq_same]

/-- The gradient obtained by varying one position is the corresponding component
of the Euclidean gradient. -/
public theorem gauss_config_gradient_apply {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Differentiable ℝ f) (X : GaussianConfigSpace n) (i : Fin n) :
    gradient (fun y => f (Function.update (ofLp X) i y)) (X i) =
      gradient (fun Y : GaussianConfigSpace n => f (ofLp Y)) X i := by
  classical
  let L : Plane →L[ℝ] GaussianConfigSpace n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)
  let F : GaussianConfigSpace n → ℝ := fun Y => f (ofLp Y)
  have hL (y : Plane) : L y = PiLp.single 2 i y := by rfl
  have hF : Differentiable ℝ F :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)).differentiable
  have hA : HasFDerivAt (fun y => X + PiLp.single 2 i (y - X i)) L (X i) := by
    simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id, hL] using (L.hasFDerivAt.comp (X i)
      ((hasFDerivAt_id (X i)).sub_const (X i))).const_add X
  have hA' : X + PiLp.single 2 i (X i - X i) = X := by simp
  have hG := (hF X).hasGradientAt
  have hGF : HasFDerivAt F (InnerProductSpace.toDual ℝ _ (gradient F X))
      (X + PiLp.single 2 i (X i - X i)) := by rwa [hA']
  have hcomp := hGF.comp (X i) hA
  have he : (InnerProductSpace.toDual ℝ _ (gradient F X)).comp L =
      InnerProductSpace.toDual ℝ Plane (gradient F X i) := by
    ext y
    change inner ℝ (gradient F X) (L y) = inner ℝ (gradient F X i) y
    rw [hL, gauss_inner_single]
  rw [he, ← hasGradientAt_iff_hasFDerivAt] at hcomp
  have heq : F ∘ (fun y => X + PiLp.single 2 i (y - X i)) =
      fun y => f (Function.update (ofLp X) i y) := by
    funext y
    simp only [Function.comp_apply, F, ← gauss_update_eq_add_single]
  rw [heq] at hcomp
  exact hcomp.gradient

/-- The coordinate jet energy agrees with the squared Euclidean gradient. -/
public theorem gauss_config_gradient_sq {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Differentiable ℝ f) (X : GaussianConfigSpace n) :
    (∑ i, ‖gradient (fun y => f (Function.update (ofLp X) i y)) (X i)‖ ^ 2) =
      ‖gradient (fun Y : GaussianConfigSpace n => f (ofLp Y)) X‖ ^ 2 := by
  simp only [gauss_config_gradient_apply hf, PiLp.norm_sq_eq_of_L2]

/-- The configuration measure in the statement is a probability measure. -/
public theorem gauss_config_probability (n : ℕ) :
    IsProbabilityMeasure (stdGaussianConfig n) := by
  simp only [stdGaussianConfig, KPZ.heatKernel_one_withDensity]
  infer_instance

private theorem gauss_config_eval {n : ℕ} (i : Fin n) :
    (stdGaussianConfig n).map (fun Y => Y i) = stdGaussian Plane := by
  simp only [stdGaussianConfig, KPZ.heatKernel_one_withDensity]
  exact (measurePreserving_eval (fun _ : Fin n => stdGaussian Plane) i).map_eq

private theorem gauss_config_indep {n : ℕ} :
    iIndepFun (fun (i : Fin n) (Y : Fin n → Plane) => Y i) (stdGaussianConfig n) := by
  simp only [stdGaussianConfig, KPZ.heatKernel_one_withDensity]
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

private theorem gauss_std_neg :
    (stdGaussian Plane).map (fun z => -z) = stdGaussian Plane :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Plane))

private theorem gauss_std_scaled_char (a : ℝ) (t : Plane) :
    charFun ((stdGaussian Plane).map (fun z => a • z)) t =
      Complex.exp (-((a : ℂ) ^ 2 * ‖t‖ ^ 2 / 2)) := by
  calc
    _ = charFun (stdGaussian Plane) (a • t) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with z
      rw [real_inner_smul_left, real_inner_smul_right]
    _ = _ := by
      rw [charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
      congr 1
      have h : (|a| * ‖t‖) ^ 2 = a ^ 2 * ‖t‖ ^ 2 := by rw [mul_pow, sq_abs]
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at hcast ⊢
      rw [mul_pow] at hcast ⊢
      rw [hcast]
      ring

/-- A difference of two distinct positions has planar Gaussian density of variance two. -/
public theorem gauss_pair_difference_density {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (stdGaussianConfig n).map (fun Y => Y i - Y j) =
      (volume : Measure Plane).withDensity (fun z => ENNReal.ofReal (heatKernel 2 z)) := by
  let := gauss_config_probability n
  have hm (k : Fin n) : Measurable (fun Y : Fin n → Plane => Y k) := measurable_pi_apply k
  have hindep := gauss_config_indep.indepFun hij
  have hneg : IndepFun (fun Y : Fin n → Plane => Y i) (fun Y => -Y j) (stdGaussianConfig n) :=
    hindep.comp measurable_id (measurable_neg : Measurable fun z : Plane => -z)
  have he : (stdGaussianConfig n).map (fun Y => -Y j) = stdGaussian Plane := by
    rw [show (fun Y : Fin n → Plane => -Y j) = (fun z : Plane => -z) ∘ (fun Y => Y j) from rfl,
      ← Measure.map_map measurable_neg (hm j), gauss_config_eval, gauss_std_neg]
  have h2 := Foundations.split_gaussian_density (0 : Plane) 2 (by norm_num)
  simp only [zero_add, sub_zero, NNReal.coe_two] at h2
  rw [← h2]
  apply Measure.ext_of_charFun
  ext t
  have hf :
      charFun ((stdGaussianConfig n).map (fun Y => Y i + -Y j)) =
        charFun ((stdGaussianConfig n).map (fun Y => Y i)) *
          charFun ((stdGaussianConfig n).map (fun Y => -Y j)) :=
    hneg.charFun_map_fun_add_eq_mul (hm i).aemeasurable (measurable_neg.comp (hm j)).aemeasurable
  simp_rw [sub_eq_add_neg]
  rw [hf, gauss_config_eval, he, gauss_std_scaled_char, Pi.mul_apply, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hh : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hh]
  ring

end KPZ

