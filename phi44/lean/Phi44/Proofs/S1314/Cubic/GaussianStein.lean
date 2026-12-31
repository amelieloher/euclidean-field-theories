module

public import Phi44.Proofs.S1314.Cubic.ReferenceDensity
public import Phi44.Proofs.S1314.Cubic.WeakGenerator
public import Phi44.Proofs.S1314.Cubic.FieldMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian integration by parts on the finite field space

Multiplying the weighted adjoint by the covariance gives the
coordinate contraction used in the Wick covariance calculation.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The nondegenerate Gaussian's coordinate moments are finite. -/
public theorem cubic_gaussian_gibbs_all_moments (C : Matrix X X ℝ) (hC : C.PosDef)
    (i : X) (n : ℕ) : MemLp (fun φ => φ i) n (gibbsLaw (cubicQuadratic C⁻¹)) := by
  rw [← (cubic_gaussian_gibbs C hC).2,
    memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable (by fun_prop)]
  exact ProbabilityTheory.IsGaussian.memLp_dual (ProbabilityTheory.multivariateGaussian 0 C)
    (EuclideanSpace.proj i) _ (ENNReal.natCast_ne_top _)

/-- The nondegenerate Gaussian's coordinate score contracts a
coordinate against the gradient with covariance `C`. -/
public theorem cubic_gaussian_stein (C : Matrix X X ℝ) (hC : C.PosDef)
    (F : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ)
    (hF : IsWeakGrad (gibbsLaw (cubicQuadratic C⁻¹)) F G)
    (i : X) :
    (∫ φ, F φ * (φ i : ℂ) ∂gibbsLaw (cubicQuadratic C⁻¹)) =
      ∑ j, (C i j : ℂ) * ∫ φ, G φ j ∂gibbsLaw (cubicQuadratic C⁻¹) := by
  let A := C⁻¹
  let H := cubicQuadratic A
  let μ := gibbsLaw H
  have hD := (cubic_gaussian_gibbs C hC).1
  have : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hAs : A.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posDef_inv_iff.mpr hC).isHermitian.eq
  have hcoord (i : X) : MemLp (fun φ => (φ i : ℂ)) 2 μ := by
    exact (cubic_gaussian_gibbs_all_moments C hC i 2).ofReal
  have hA₂ (j : X) : MemLp (fun φ => ((A *ᵥ φ) j : ℂ)) 2 μ := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    exact memLp_finsetSum (f := fun i (φ : X → ℝ) => (A j i : ℂ) * (φ i : ℂ)) univ
      fun i _ => (hcoord i).const_mul _
  have hscore (j : X) (φ : X → ℝ) :
      sitePartial j H φ * (1 : ℝ) - sitePartial j (fun _ => 1) φ = (A *ᵥ φ) j := by
    rw [mul_one, cubic_quadratic_partial A hAs]
    simp [sitePartial]
  have hV (j : X) :
      (∫ φ, G φ j ∂μ) = ∫ φ, F φ * ((A *ᵥ φ) j : ℂ) ∂μ := by
    have hh := cubic_weighted_adjoint (H := H) (cubic_quadratic_contDiff A) hF j (fun _ => 1)
      contDiff_const (by simpa only [Complex.ofReal_one] using (memLp_const (1 : ℂ)))
      (by simpa only [hscore] using hA₂ j)
    change (∫ φ, G φ j * ((1 : ℝ) : ℂ) ∂gibbsLaw H) =
      ∫ φ, F φ * ((sitePartial j H φ * 1 - sitePartial j (fun _ => 1) φ : ℝ) : ℂ) ∂gibbsLaw H at hh
    simp_rw [hscore] at hh
    simpa only [Complex.ofReal_one, mul_one] using hh
  have hCA : C * A = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hφ (φ : X → ℝ) : φ i = ∑ j, C i j * (A *ᵥ φ) j := by
    change φ i = (C *ᵥ (A *ᵥ φ)) i
    rw [mulVec_mulVec, hCA, one_mulVec]
  calc
    _ = ∫ φ, ∑ j, (C i j : ℂ) * (F φ * ((A *ᵥ φ) j : ℂ)) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun φ => ?_
      change F φ * (φ i : ℂ) = _
      rw [hφ φ]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      have hh (j : X) : Integrable (fun φ => (C i j : ℂ) * (F φ * ((A *ᵥ φ) j : ℂ))) μ :=
        (hF.1.integrable_mul (hA₂ j)).const_mul _
      change _ = ∑ j, (C i j : ℂ) * ∫ φ, G φ j ∂μ
      rw [integral_finsetSum _ (fun j _ => hh j)]
      simp only [integral_const_mul, ← hV]

end Phi44.Proofs
