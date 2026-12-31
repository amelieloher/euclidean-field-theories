module

public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Ehrhard.GaussianHeat
public import KPZ.Proofs.Foundations.FormBound.Coordinates
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gaussian heat averages in scalar coordinates

Adapted from `Critical2DKPZ.Gaussian.standardGaussianMeasure_eq_withDensity` in
https://github.com/scottnarmstrong/Critical2DKPZ. This extends its product-density
calculation to a displaced Gaussian with a common positive variance in all coordinates.
The second identity identifies this Gaussian average with the free particle heat kernel.
-/

open MeasureTheory ProbabilityTheory
open KPZ.Ehrhard (shiftAverage)
open KPZ.Ehrhard.Gaussian (coordinateDerivative standardGaussianMeasure)
open scoped ENNReal NNReal

namespace KPZ.Foundations.FormBound

private theorem pi_gaussian_eq_density {n : ℕ} (a : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i => gaussianReal (a i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF (a i) v (x i)) := by
  classical
  refine Measure.pi_eq (μ := fun i : Fin n => gaussianReal (a i) v) (fun s hs => ?_)
  have hset : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hset, ← lintegral_indicator hset]
  have hprod : Integrable
      (fun x : Fin n → ℝ => ∏ i, (Set.indicator (s i) (gaussianPDFReal (a i) v)) (x i))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) := by
    apply Integrable.fintype_prod
    intro i
    exact (integrable_gaussianPDFReal (a i) v).indicator (hs i)
  have hnonneg : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ))]
      (fun x : Fin n → ℝ => ∏ i, (Set.indicator (s i) (gaussianPDFReal (a i) v)) (x i)) :=
    Filter.Eventually.of_forall (fun x => Finset.prod_nonneg fun i _ => by
      by_cases hx : x i ∈ s i
      · rw [Set.indicator_of_mem hx]
        exact gaussianPDFReal_nonneg (a i) v _
      · rw [Set.indicator_of_notMem hx]
        )
  have hpoint :
      (Set.univ.pi s).indicator (fun x => ∏ i, gaussianPDF (a i) v (x i)) =
        (fun x : Fin n → ℝ => ENNReal.ofReal
          (∏ i, (Set.indicator (s i) (gaussianPDFReal (a i) v)) (x i))) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · have hxi : ∀ i, x i ∈ s i := by simpa using hx
      simp only [Set.indicator_of_mem hx]
      rw [ENNReal.ofReal_prod_of_nonneg]
      · congr 1
        funext i
        simp [Set.indicator_of_mem (hxi i), gaussianPDF]
      · intro i hi
        by_cases hxi' : x i ∈ s i
        · simp [Set.indicator_of_mem hxi', gaussianPDFReal_nonneg]
        · simp [Set.indicator_of_notMem hxi']
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        have hnot : ¬ ∀ i, x i ∈ s i := by
          intro hall
          exact hx (Set.mem_pi.2 (fun i _ => hall i))
        exact not_forall.mp hnot
      rw [Set.indicator_of_notMem hx]
      have hzero : (s i).indicator (gaussianPDFReal (a i) v) (x i) = 0 :=
        Set.indicator_of_notMem hi _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
      simp
  rw [hpoint]
  change (∫⁻ x : Fin n → ℝ, ENNReal.ofReal
      (∏ i, (Set.indicator (s i) (gaussianPDFReal (a i) v)) (x i)) ∂
        (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod hnonneg]
  · rw [integral_fintype_prod_eq_prod]
    simp_rw [integral_indicator (hs _), gaussianReal_apply_eq_integral _ hv]
    rw [← ENNReal.ofReal_prod_of_nonneg]
    intro i hi
    exact integral_nonneg fun x => gaussianPDFReal_nonneg (a i) v x

private theorem shift_standardGaussian {n : ℕ} (a : Fin n → ℝ) {v : ℝ≥0} :
    (standardGaussianMeasure n).map (fun z => a + Real.sqrt v • z) =
      Measure.pi (fun i => gaussianReal (a i) v) := by
  unfold standardGaussianMeasure
  change (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
    (fun z i => a i + Real.sqrt v * z i) = _
  have hh (i : Fin n) : AEMeasurable (fun z : ℝ => a i + Real.sqrt v * z) (gaussianReal 0 1) :=
    (continuous_const.add (continuous_id.const_mul _)).aemeasurable
  rw [Measure.pi_map_pi hh]
  congr 1
  funext i
  have he : (fun r : ℝ => a i + Real.sqrt v * r) =
      (fun r => a i + r) ∘ (fun r => Real.sqrt v * r) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp

/-- The shifted Gaussian average is the scalar-coordinate heat integral. -/
public theorem shiftAverage_density {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (a : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    shiftAverage f a (Real.sqrt v) =
      ∫ x, (∏ i, gaussianPDFReal (a i) v (x i)) * f x := by
  have hm : Measurable (fun z : Fin n → ℝ => a + Real.sqrt v • z) := by fun_prop
  rw [shiftAverage, ← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    shift_standardGaussian, pi_gaussian_eq_density a hv]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.prod_lt_top fun _ _ => gaussianPDF_lt_top)]
  simp only [ENNReal.toReal_prod, toReal_gaussianPDF, smul_eq_mul]

private theorem heatKernel_scalar_prod {t : ℝ} (ht : 0 < t) (x y : Plane) :
    heatKernel t (y - x) =
      ∏ j : Fin 2, gaussianPDFReal (x j) ⟨t, ht.le⟩ (y j) := by
  simp only [heatKernel, Fin.prod_univ_two, gaussianPDFReal]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change -((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / (2 * t) =
    -(y 0 - x 0) ^ 2 / (2 * t) + -(y 1 - x 1) ^ 2 / (2 * t)
  ring

/-- In particle coordinates, free heat integration is a shifted standard Gaussian average. -/
public theorem particle_heat_integral_eq_shiftAverage {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (hf : Measurable f) (x : Fin n → Plane) {t : ℝ} (ht : 0 < t) :
    (∫ y, (∏ i, heatKernel t (y i - x i)) * f y) =
      shiftAverage (f ∘ (flatten n).symm) (flatten n x) (Real.sqrt t) := by
  let e := flatten n
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : v ≠ 0 := by
    intro h
    exact ht.ne' (congrArg NNReal.toReal h)
  have he : Measurable e.symm := e.symm.continuous.measurable
  have hrep := shiftAverage_density (f ∘ e.symm) (hf.comp he) (e x) hv
  change _ = shiftAverage (f ∘ e.symm) (e x) (Real.sqrt ↑v)
  rw [hrep]
  simp only [Function.comp_def]
  have hpres := (flatten_preserving n).integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => (∏ k, gaussianPDFReal (e x k) v (z k)) * f (e.symm z))
  rw [← hpres]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∏ i, heatKernel t (y i - x i)) * f y =
    (∏ k, gaussianPDFReal (e x k) v (e y k)) * f (e.symm (e y))
  rw [e.symm_apply_apply]
  congr 1
  simp_rw [heatKernel_scalar_prod ht]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun ⟨i, j⟩ => by
    rw [show e x (finProdFinEquiv (i, j)) = x i j from flatten_apply x i j,
      show e y (finProdFinEquiv (i, j)) = y i j from flatten_apply y i j]

/-- The sum of squares in the particle form is the scalar coordinate sum of squares. -/
public theorem particle_gradient_sq_comp_flatten {n : ℕ} {f : (Fin (n * 2) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x : Fin n → Plane) :
    (∑ i, ∑ j : Fin 2, (fderiv ℝ (f ∘ flatten n) x
      (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) =
      ∑ k, coordinateDerivative f k (flatten n x) ^ 2 := by
  have hd := ((hf (flatten n x)).hasFDerivAt.comp x (flatten n).hasFDerivAt).fderiv
  simp_rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, flatten_single]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl

end KPZ.Foundations.FormBound
