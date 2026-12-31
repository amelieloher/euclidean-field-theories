module

public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals

/-!
# Moving-frame marginal for DensityTransferBound (L1509–L1514)

Restrict the ambient Gaussian to the sampled sites and project onto orthonormal tangent frames.
-/

public section

namespace SigmaModel.DensityTransferBound

open Bg GaussianCoordinates Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n d : ℕ}

/-- The coordinate law after a linear projection of the ambient noise. -/
theorem projected_gaussian_marginal (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (j : κ ↪ ι)
    {τ : Type} [Fintype τ] [DecidableEq τ] (A : Matrix τ (AmbientIndex κ n) ℝ) :
    let J (p : AmbientIndex κ n) : AmbientIndex ι n := (j p.1, p.2)
    (gaussianCoords 0 (componentwise n C)).map (fun z => A *ᵥ (z ∘ J)) =
      gaussianCoords 0 (A * componentwise n (C.submatrix j j) * Aᵀ) := by
  intro J
  have hS : (componentwise n C).PosSemidef := hC.kronecker Matrix.PosSemidef.one
  let R : Matrix (AmbientIndex κ n) (AmbientIndex κ n) ℝ :=
    componentwise n (C.submatrix j j)
  have hR : (componentwise n C).submatrix J J = R := rfl
  have hR₀ : R.PosSemidef := hR ▸ hS.submatrix J
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  let f : (AmbientIndex κ n → ℝ) → (τ → ℝ) := fun z => A *ᵥ z
  have hf : Measurable f := by
    unfold f Matrix.mulVec dotProduct
    fun_prop
  have hJ : Measurable (fun z : AmbientIndex ι n → ℝ => z ∘ J) :=
    Measurable.of_eval fun p => measurable_pi_apply (J p)
  have hm := SpinContraction.centered_gaussian_marginal J (componentwise n C) hS
  rw [hR] at hm
  change (gaussianCoords 0 (componentwise n C)).map (fun z => z ∘ J) = _ at hm
  change (gaussianCoords 0 (componentwise n C)).map (f ∘ fun z => z ∘ J) = _
  rw [← Measure.map_map hf hJ, hm]
  have hA := GaussianAffineImage.proof (0 : EuclideanSpace ℝ (AmbientIndex κ n))
    (0 : EuclideanSpace ℝ τ) R A hR₀
  dsimp only at hA
  simp only [zero_add, map_zero] at hA
  change (gaussianCoords 0 R).map f = gaussianCoords 0 (A * R * Aᵀ)
  simp only [gaussianCoords, WithLp.toLp_zero]
  have ho {α : Type} [Fintype α] : Measurable (@WithLp.ofLp 2 (α → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : α => ℝ)).measurable
  have he : f ∘ WithLp.ofLp = WithLp.ofLp ∘ L := rfl
  rw [Measure.map_map hf ho, he, ← Measure.map_map ho L.continuous.measurable, hA]

/-- Orthogonal rows preserve the covariance's spectral lower bound under projection. -/
theorem projected_covariance_lower {ι τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (C : Matrix ι ι ℝ) (A : Matrix τ (AmbientIndex ι n) ℝ)
    (γ : ℝ) (hC : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef) (hA : A * Aᵀ = 1) :
    (A * componentwise n C * Aᵀ - γ • (1 : Matrix τ τ ℝ)).PosSemidef := by
  have h := hC.kronecker (Matrix.PosSemidef.one (n := Fin n) (R := ℝ))
  have h₀ : (componentwise n C - γ • 1).PosSemidef := by
    have he : (C - γ • (1 : Matrix ι ι ℝ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
        componentwise n C - γ • 1 := by
      rw [sub_eq_add_neg, ← neg_smul, Matrix.add_kronecker, Matrix.smul_kronecker,
        Matrix.one_kronecker_one, neg_smul, ← sub_eq_add_neg]
      rfl
    exact he ▸ h
  have h₁ := h₀.mul_mul_conjTranspose_same A
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hA] using h₁


/-- Pass from the quadratic lower bound on a window to its principal matrix bound. -/
theorem window_covariance_lower {V : Type} [DecidableEq V]
    (P D : V → V → ℝ) (E : Finset V) (r γ : ℝ)
    (h : ∀ f : V → ℝ, γ * ∑ x ∈ E, f x ^ 2 ≤
      ∑ x ∈ E, ∑ y ∈ E, f x * windowCov P D E r 0 x y * f y) :
    ((Matrix.of fun x y : E => windowCov P D E r 0 x y) - γ • 1).PosSemidef := by
  let C : Matrix E E ℝ := Matrix.of fun x y : E => windowCov P D E r 0 x y
  have hsym : C.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext x y
    change windowCov P D E r 0 y x = windowCov P D E r 0 x y
    simp only [windowCov, add_comm]
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨?_, fun f => ?_⟩
  · exact hsym.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all γ))
  let F (x : V) := if hx : x ∈ E then f ⟨x, hx⟩ else 0
  have hF (x : E) : F x = f x := dite_eq_left x.property
  have hq := h F
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  suffices γ * (∑ x : E, f x ^ 2) ≤ ∑ x : E, ∑ y : E, f x * C x y * f y by
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, pow_two] using this
  have hs (g : V → ℝ) : ∑ x : E, g x = ∑ x ∈ E, g x := Finset.sum_attach E g
  rw [← hs (fun x => F x ^ 2), ← hs] at hq
  simpa only [← hs, hF, C, Matrix.of_apply] using hq


/-- Affine transport in ordinary real coordinates. -/
theorem affine_gaussian_coords {ι τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (m : ι → ℝ) (b : τ → ℝ)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (A : Matrix τ ι ℝ) :
    (gaussianCoords m C).map (fun z => b + A *ᵥ z) =
      gaussianCoords (b + A *ᵥ m) (A * C * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  let U : (ι → ℝ) → τ → ℝ := fun z => b + A *ᵥ z
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ τ := fun z => WithLp.toLp 2 b + L z
  have hU : Measurable U := by
    unfold U Matrix.mulVec dotProduct
    fun_prop
  have hF : Measurable F := measurable_const.add L.continuous.measurable
  have ho {α : Type} [Fintype α] : Measurable (@WithLp.ofLp 2 (α → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : α => ℝ)).measurable
  have he : U ∘ WithLp.ofLp = WithLp.ofLp ∘ F := rfl
  simp only [gaussianCoords]
  rw [Measure.map_map hU ho, he, ← Measure.map_map ho hF]
  have h := GaussianAffineImage.proof (WithLp.toLp 2 m) (WithLp.toLp 2 b) C A hC
  change (multivariateGaussian (WithLp.toLp 2 m) C).map F = _ at h
  rw [h]
  rfl

end

end SigmaModel.DensityTransferBound

