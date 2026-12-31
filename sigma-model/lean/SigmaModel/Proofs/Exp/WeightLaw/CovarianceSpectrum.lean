module

public import SigmaModel.Proofs.Exp.WeightLaw.StepCovariance
public import SigmaModel.Proofs.Exp.FarPrediction.WindowLinear

/-! # Finite covariance spectral bounds from the window quadratic estimate (L7085). -/

public section

namespace SigmaModel.WeightLaw

open Matrix
open scoped Matrix

/-- The quadratic lower bound on a window induces the same matrix lower bound on the
finite free-site subtype. -/
theorem covariance_spectral_lower {G : Type} [DecidableEq G]
    (E : Finset G) (A d : G → G → ℝ) (r γ : ℝ)
    (hQ : ∀ f : G → ℝ, γ*(∑ x ∈ E, f x ^ 2) ≤
      ∑ x ∈ E, ∑ y ∈ E, f x * windowCov A d E r 0 x y * f y) :
    (Matrix.of (fun x y : E => windowCov A d E r 0 x y) -
      γ • (1 : Matrix E E ℝ)).PosSemidef := by
  let C : Matrix E E ℝ := fun x y => windowCov A d E r 0 x y
  change (C-γ • 1).PosSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun f => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one]
    congr 1
    ext i j
    exact FarPrediction.windowCov_symmetric A d E r 0 j i
  · classical
    let u (x : G) : ℝ := if h : x ∈ E then f ⟨x,h⟩ else 0
    have h := hQ u
    have hu (x : E) : u x = f x := by simp [u,x.property]
    have he₁ : (∑ x ∈ E, u x ^ 2) = ∑ x : E, f x ^ 2 := by
      rw [← Finset.sum_coe_sort]
      simp only [hu]
    have he₂ : (∑ x ∈ E, ∑ y ∈ E, u x * windowCov A d E r 0 x y * u y) =
        ∑ x : E, ∑ y : E, f x * C x y * f y := by
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_coe_sort]
      simp only [hu]
      rfl
    rw [he₁,he₂] at h
    simp only [star_trivial]
    change 0 ≤ f ⬝ᵥ ((C-γ • (1 : Matrix E E ℝ)) *ᵥ f)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, pow_two] using h

end SigmaModel.WeightLaw


