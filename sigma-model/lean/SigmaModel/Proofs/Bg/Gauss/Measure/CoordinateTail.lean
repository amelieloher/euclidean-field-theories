module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import Mathlib.Probability.Moments.Basic

/-!
# GaussianCoordinateTail

The maximum bounds used at L3170 and L3979, via the one-dimensional Chernoff bound.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.Bg

private theorem gaussianReal_upper_tail (v : ℝ≥0) {K t : ℝ}
    (hK : 0 < K) (ht : 0 ≤ t) (hv : (v : ℝ) ≤ K) :
    gaussianReal 0 v {x | t ≤ x} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * K))) := by
  let s := t / K
  have hs : 0 ≤ s := div_nonneg ht hK.le
  have h := measure_ge_le_exp_mul_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
    t hs (integrable_exp_mul_gaussianReal s)
  simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add, ← Real.exp_add] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (Real.exp_le_exp.mpr ?_)
  calc
    -s * t + ↑v * s ^ 2 / 2 ≤ -s * t + K * s ^ 2 / 2 := by gcongr
    _ = -(t ^ 2) / (2 * K) := by dsimp [s]; field_simp; ring

private theorem gaussianReal_abs_tail (v : ℝ≥0) {K t : ℝ}
    (hK : 0 < K) (ht : 0 ≤ t) (hv : (v : ℝ) ≤ K) :
    gaussianReal 0 v {x | t ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * K))) := by
  have he : {x : ℝ | t ≤ |x|} = {x | t ≤ x} ∪ (fun x : ℝ => -x) ⁻¹' {x | t ≤ x} := by
    ext x
    simp [abs_eq_max_neg, le_max_iff]
  have hm : gaussianReal 0 v ((fun x : ℝ => -x) ⁻¹' {x | t ≤ x}) =
      gaussianReal 0 v {x | t ≤ x} := by
    change gaussianReal 0 v ((fun x : ℝ => -x) ⁻¹' Set.Ici t) = _
    rw [← Measure.map_apply (by fun_prop : Measurable fun x : ℝ => -x) measurableSet_Ici,
      gaussianReal_map_neg, neg_zero]
    rfl
  rw [he, two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  refine (measure_union_le _ _).trans ?_
  rw [hm]
  exact add_le_add (gaussianReal_upper_tail v hK ht hv) (gaussianReal_upper_tail v hK ht hv)

theorem GaussianCoordinateTail.proof : GaussianCoordinateTail.Stmt := by
  intro ι _ _ S K t hS hK ht hdiag
  let ν := multivariateGaussian 0 S
  let E (i : ι) := {x : EuclideanSpace ℝ ι | t ≤ |x i|}
  have he : {x : EuclideanSpace ℝ ι | ∃ i, t ≤ |x i|} = ⋃ i, E i := by
    ext x
    simp [E]
  rw [he]
  change ν (⋃ i, E i) ≤ _
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  calc
    ∑ i, ν (E i) ≤ ∑ _ : ι, ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * K))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
      have hm : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
      rw [show E i = (fun x : EuclideanSpace ℝ ι => x i) ⁻¹' {x : ℝ | t ≤ |x|} from rfl,
        ← Measure.map_apply h.measurable hm, h.map_eq]
      apply gaussianReal_abs_tail _ hK ht
      simpa only [Real.coe_toNNReal _ (hS.diag_nonneg)] using hdiag i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end SigmaModel.Bg
