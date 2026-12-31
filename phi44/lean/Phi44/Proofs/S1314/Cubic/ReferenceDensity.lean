module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quadratic Gibbs density for the Gaussian reference

The reference law may be used in the same weighted integration by
parts as the interacting law, with score `C⁻¹ φ`.
-/

open Matrix MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] public noncomputable def cubicQuadratic (A : Matrix X X ℝ) (φ : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (φ ⬝ᵥ A *ᵥ φ)

private noncomputable def cubic_bilin (A : Matrix X X ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

omit [DecidableEq X] in
private theorem cubic_bilin_apply (A : Matrix X X ℝ) (x y : X → ℝ) :
    cubic_bilin A x y = 1 / 2 * (x ⬝ᵥ A *ᵥ y) := by
  simp [cubic_bilin, dotProduct]

omit [DecidableEq X] in
public theorem cubic_quadratic_contDiff (A : Matrix X X ℝ) : ContDiff ℝ ∞ (cubicQuadratic A) := by
  have he : cubicQuadratic A = fun x => cubic_bilin A x x := funext fun x => (cubic_bilin_apply A x x).symm
  rw [he]
  exact ((cubic_bilin A).contDiff.comp contDiff_id).clm_apply contDiff_id

public theorem cubic_quadratic_partial (A : Matrix X X ℝ) (hA : A.IsSymm) (i : X) (φ : X → ℝ) :
    sitePartial i (cubicQuadratic A) φ = (A *ᵥ φ) i := by
  have he : cubicQuadratic A = fun x => cubic_bilin A x x := funext fun x => (cubic_bilin_apply A x x).symm
  have hh := ((cubic_bilin A).hasFDerivAt_of_bilinear (hasFDerivAt_id φ) (hasFDerivAt_id φ)).fderiv
  simp only [id_eq] at hh
  unfold sitePartial
  rw [he, hh]
  rw [_root_.add_apply]
  change cubic_bilin A φ (Pi.single i 1) + cubic_bilin A (Pi.single i 1) φ = _
  simp only [cubic_bilin_apply]
  have hsym (x y : X → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    simpa only [hA.eq] using dotProduct_transpose_mulVec A x y
  rw [hsym φ (Pi.single i 1)]
  simp [dotProduct, Pi.single_apply, ite_mul]
  ring

/-- The nondegenerate Gaussian with covariance `C` has the
normalized Gibbs density with precision `C⁻¹`. -/
public theorem cubic_gaussian_gibbs (C : Matrix X X ℝ) (hC : C.PosDef) :
    HasGibbsDensity (cubicQuadratic C⁻¹) ∧
      (ProbabilityTheory.multivariateGaussian 0 C).map WithLp.ofLp = gibbsLaw (cubicQuadratic C⁻¹) := by
  have h := gibbsLawQuadratic X C⁻¹ 0 (posDef_inv_iff.mpr hC)
  have he : (fun φ => 1 / 2 * (φ ⬝ᵥ (C⁻¹ *ᵥ φ)) - (0 : X → ℝ) ⬝ᵥ φ) = cubicQuadratic C⁻¹ := by
    funext φ
    simp [cubicQuadratic]
  rw [he, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC.isUnit), mulVec_zero, WithLp.toLp_zero] at h
  exact ⟨h.1, h.2.symm⟩

public theorem cubic_refLaw_eq_gibbs {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}
    (hC : (refCov b m N ν t).PosDef) :
    refLaw b m N ν t = gibbsLaw (cubicQuadratic (refCov b m N ν t)⁻¹) :=
  (cubic_gaussian_gibbs _ hC).2

public theorem cubic_quadratic_translate {N : ℕ} [NeZero N] (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : ∀ i j a, A (i + a) (j + a) = A i j) (a : TorusSite N) (φ : TorusField N) :
    cubicQuadratic A (fun x => φ (x + a)) = cubicQuadratic A φ := by
  unfold cubicQuadratic
  congr 1
  let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
  change (∑ i, φ (i + a) * ∑ j, A i j * φ (j + a)) = ∑ i, φ i * ∑ j, A i j * φ j
  calc
    _ = ∑ i, φ (i + a) * ∑ j, A (i + a) (j + a) * φ (j + a) := by simp only [hA]
    _ = ∑ i, φ (i + a) * ∑ j, A (i + a) j * φ j :=
      Finset.sum_congr rfl fun i _ => congrArg (φ (i + a) * ·)
        (Equiv.sum_comp e (fun j => A (i + a) j * φ j))
    _ = _ := Equiv.sum_comp e (fun i => φ i * ∑ j, A i j * φ j)

end Phi44.Proofs
