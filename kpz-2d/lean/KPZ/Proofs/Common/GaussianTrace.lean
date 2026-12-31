module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Quadratic moments of a standard Gaussian

The expectation of a bilinear form evaluated twice at a standard Gaussian
is the trace of the form in an orthonormal basis.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace KPZ

/-- Gaussian averaging of a bilinear form gives its trace. -/
theorem gaussian_bilinear_trace {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∫ g, B g g ∂stdGaussian E = ∑ i, B (e i) (e i) := by
  classical
  have hLp := IsGaussian.memLp_id (stdGaussian E) 2 (by simp)
  have hc (i j : ι) :
      ∫ g, ⟪e i, g⟫ * ⟪e j, g⟫ ∂stdGaussian E = if i = j then 1 else 0 := by
    have H := covarianceBilin_apply hLp (e i) (e j)
    dsimp only [id_eq] at H
    rw [integral_id_stdGaussian, covarianceBilin_stdGaussian, innerSL_apply_apply,
      e.inner_eq_ite] at H
    simpa only [sub_zero] using H.symm
  have hi (i j : ι) : Integrable (fun g => ⟪e i, g⟫ * ⟪e j, g⟫) (stdGaussian E) :=
    ((innerSL ℝ (e i)).comp_memLp' hLp).integrable_mul ((innerSL ℝ (e j)).comp_memLp' hLp)
  have he (g : E) : B g g = ∑ i, ∑ j, (⟪e i, g⟫ * ⟪e j, g⟫) * B (e i) (e j) := by
    conv_lhs => rw [← e.sum_repr' g]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  conv_lhs => rw [integral_congr_ae (ae_of_all _ he)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hi i j).mul_const _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
  simp only [integral_mul_const, hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end KPZ
