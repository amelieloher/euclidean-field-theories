module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Quartic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The input Wick Hessian has zero Gaussian average

The Hessian of the Wick quartic is a sum of centered squares of
linear Gaussian observables. This identifies the averaged Hessian of
the input remainder in the expansion on paper line 2051.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private theorem stepA_reference_linear_square (hC : (refCov b m N ν t).PosDef) (v : TorusField N) :
    Integrable (fun φ => (v ⬝ᵥ φ)^2) (refLaw b m N ν t) ∧
    ∫ φ, (v ⬝ᵥ φ)^2 ∂refLaw b m N ν t = v ⬝ᵥ refCov b m N ν t *ᵥ v := by
  let C := refCov b m N ν t
  let μ := multivariateGaussian 0 C
  let w : EuclideanSpace ℝ (TorusSite N) := WithLp.toLp 2 v
  let L : StrongDual ℝ (EuclideanSpace ℝ (TorusSite N)) := innerSL ℝ w
  have he (φ : EuclideanSpace ℝ (TorusSite N)) : L φ = v ⬝ᵥ WithLp.ofLp φ := by
    change ⟪w, φ⟫ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hm := IsGaussian.memLp_two_id (μ := μ)
  have hl : MemLp L 2 μ := L.comp_memLp' hm
  have hi : Integrable (fun φ => (L φ)^2) μ := by
    have hp := hl.integrable_mul hl
    change Integrable (fun φ => L φ * L φ) μ at hp
    simpa only [pow_two] using hp
  have hmean : ∫ φ, L φ ∂μ = 0 := by
    rw [L.integral_comp_id_comm (hm.integrable (by norm_num))]
    change L (∫ φ, φ ∂multivariateGaussian 0 C) = 0
    rw [integral_id_multivariateGaussian, map_zero]
  have hv := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (TorusSite N))) hC.posSemidef w w
  rw [covarianceBilin_self hm] at hv
  change Var[L; μ] = _ at hv
  rw [variance_eq_sub hl, hmean, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  have hf : Continuous (fun φ : TorusField N => (v ⬝ᵥ φ)^2) := by
    unfold dotProduct
    fun_prop
  constructor
  · rw [refLaw, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
    exact hi.congr (Filter.Eventually.of_forall fun φ => congrArg (· ^ 2) (he φ))
  · rw [refLaw, integral_map (by fun_prop) hf.aestronglyMeasurable]
    calc
      _ = ∫ φ, (L φ)^2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun φ => congrArg (· ^ 2) (he φ).symm)
      _ = _ := hv

/-- The order-two input Wick jet is integrable and its mean vanishes. -/
public theorem stepA_wickHessian_avg (hC : (refCov b m N ν t).PosDef) (x y : TorusSite N) :
    Integrable (fun φ => hessian (quarticPart b m N ν t g) φ x y) (refLaw b m N ν t) ∧
    ∫ φ, hessian (quarticPart b m N ν t g) φ x y ∂refLaw b m N ν t = 0 := by
  let J := condMean b 0 m N ν t
  let C := refCov b m N ν t
  let μ := refLaw b m N ν t
  let f (u : TorusSite (b ^ (m - 0) * N)) (φ : TorusField N) :=
    ((J u ⬝ᵥ φ)^2 - (J u ⬝ᵥ C *ᵥ J u)) * (J u x * J u y)
  have hm : IsProbabilityMeasure μ := by unfold μ refLaw; infer_instance
  have hc (u : TorusSite (b ^ (m - 0) * N)) :
      levelZeroCov b m N ν t u u = J u ⬝ᵥ C *ᵥ J u := by
    rw [levelZeroCov, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, J, C]
  have hf (φ : TorusField N) :
      hessian (quarticPart b m N ν t g) φ x y = (3 * ν^2 * g) * ∑ u, f u φ := by
    rw [hessian, Matrix.of_apply, stepA_quartic_jet]
    norm_num [Nat.descFactorial, Fin.prod_univ_two, hc, f, Matrix.mulVec, J]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hi (u) : Integrable (f u) μ :=
    ((stepA_reference_linear_square hC (J u)).1.sub (integrable_const _)).mul_const _
  have hI : Integrable (fun φ => ∑ u, f u φ) μ :=
    integrable_finsetSum _ (fun u _ => hi u)
  have hz (u) : ∫ φ, f u φ ∂μ = 0 := by
    rw [show f u = fun φ => ((J u ⬝ᵥ φ)^2 - (J u ⬝ᵥ C *ᵥ J u)) * (J u x * J u y) from rfl,
      integral_mul_const, integral_sub (stepA_reference_linear_square hC (J u)).1 (integrable_const _),
      (stepA_reference_linear_square hC (J u)).2, integral_const]
    simp [C]
  simp only [hf]
  constructor
  · exact hI.const_mul _
  · rw [integral_const_mul, integral_finsetSum _ (fun u _ => hi u)]
    simp [hz]

end Phi44.Proofs
