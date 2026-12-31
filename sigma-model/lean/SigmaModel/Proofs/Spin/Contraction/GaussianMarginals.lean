module

public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment

/-!
# Gaussian marginals for SpinCentredContraction

At L3445–L3449 the coordinate moment bound for one spin depends on the
number of spin components, independently of the auxiliary torus size.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory ProbabilityTheory Bg
open scoped Matrix ENNReal

/-- Select coordinates from a centred Gaussian. -/
theorem centered_gaussian_marginal {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (j : J → I) (P : Matrix I I ℝ) (hP : P.PosSemidef) :
    (gaussianCoords 0 P).map (fun z a => z (j a)) = gaussianCoords 0 (P.submatrix j j) := by
  let A : Matrix J I ℝ := fun a b => if b = j a then 1 else 0
  let T : (I → ℝ) → (J → ℝ) := fun z a => z (j a)
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have hT : Measurable T := Measurable.of_eval fun a => measurable_pi_apply (j a)
  have he : T ∘ WithLp.ofLp = WithLp.ofLp ∘ L := by
    funext z a
    change z (j a) = (A *ᵥ z.ofLp) a
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  have hAP (a : J) (i : I) : (A * P) a i = P (j a) i := by
    rw [Matrix.mul_apply]
    simp [A, ite_mul]
  have hA : A * P * Aᵀ = P.submatrix j j := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [hAP]
    change (∑ i, P (j a) i * (if i = j b then 1 else 0)) = P (j a) (j b)
    simp [mul_ite]
  have h := (GaussianAffineImage.proof (0 : EuclideanSpace ℝ I)
    (0 : EuclideanSpace ℝ J) P A hP)
  dsimp only at h
  simp only [zero_add, map_zero, hA] at h
  change (gaussianCoords 0 P).map T = _
  simp only [gaussianCoords, WithLp.toLp_zero]
  rw [Measure.map_map hT (by fun_prop), he, ← Measure.map_map (by fun_prop) L.continuous.measurable,
    h]

/-- A coordinate moment has a constant uniform in the dimension of the original Gaussian. -/
theorem centered_gaussian_marginal_moment {J : Type*} [Fintype J] [DecidableEq J]
    (p : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (j : J → I) (P : Matrix I I ℝ), P.PosSemidef → (∀ a, P (j a) (j a) ≤ K) →
      let G := fun z : I → ℝ => (1 + ‖(WithLp.toLp 2 fun a => z (j a) :
        EuclideanSpace ℝ J)‖) ^ p
      Integrable G (gaussianCoords 0 P) ∧ (∫ z, G z ∂gaussianCoords 0 P) ≤ C := by
  obtain ⟨C, hC, hMom⟩ := GaussianPolynomialMoment.proof p
  refine ⟨C * (1 + Fintype.card J) ^ p * (1 + Real.sqrt K) ^ p, by positivity, ?_⟩
  intro I _ _ j P hP hDiag G
  let T : (I → ℝ) → (J → ℝ) := fun z a => z (j a)
  let U : (J → ℝ) → EuclideanSpace ℝ J := WithLp.toLp 2
  let F (z : EuclideanSpace ℝ J) := (1 + ‖z‖) ^ p
  have hT : Measurable T := Measurable.of_eval fun a => measurable_pi_apply (j a)
  have hU : Measurable U := (PiLp.continuous_toLp 2 _).measurable
  have hF : Continuous F := by unfold F; fun_prop
  have hmap : (gaussianCoords 0 P).map (U ∘ T) =
      multivariateGaussian 0 (P.submatrix j j) := by
    rw [← Measure.map_map hU hT, centered_gaussian_marginal j P hP, gaussianCoords,
      Measure.map_map hU (by fun_prop), WithLp.toLp_zero]
    rw [show U ∘ WithLp.ofLp = id by funext z; rfl, Measure.map_id]
  have h := hMom (P.submatrix j j) K (hP.submatrix j) hK hDiag
  change Integrable F (multivariateGaussian 0 (P.submatrix j j)) ∧
    (∫ z, F z ∂multivariateGaussian 0 (P.submatrix j j)) ≤ _ at h
  rw [← hmap] at h
  refine ⟨h.1.comp_measurable (hU.comp hT), ?_⟩
  rw [integral_map (hU.comp hT).aemeasurable hF.aestronglyMeasurable] at h
  exact h.2

end SigmaModel.SpinContraction
