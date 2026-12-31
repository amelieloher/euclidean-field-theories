module

public import Phi44.Defs.S8a.StepObjects

/-!
# Relabeling the Gaussian reference and the mass term

A symmetry of the fine Laplacian intertwined by the block average is
a symmetry of the coarse precision and its mass derivative.
-/

open Matrix

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]

/-- Covariance symmetry inherited from a symmetry of the block
correspondence and the fine Laplacian. -/
public theorem stepA_reference_equiv (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N))
    (hblock : (blockAvg (b ^ m) N).submatrix σ τ = blockAvg (b ^ m) N)
    (hLap : (laplacian (b ^ m * N)).submatrix τ τ = laplacian (b ^ m * N))
    (ν t : ℝ) :
    (refCov b m N ν t).submatrix σ σ = refCov b m N ν t := by
  let T := blockAvg (b ^ m) N
  let A := refEnergy b m N ν t
  have hsm : (smoothing (b ^ m * N)).submatrix τ τ = smoothing (b ^ m * N) := by
    unfold smoothing
    change (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix τ τ +
      (64 : ℝ)⁻¹ • (laplacian (b ^ m * N)).submatrix τ τ = _
    rw [submatrix_one_equiv, hLap]
  have hA : A.submatrix τ τ = A := by
    change ν • ((-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹).submatrix τ τ) +
      (t / ((b : ℝ)^m)^2) • (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix τ τ = _
    rw [← submatrix_mul_equiv _ _ τ τ τ, ← inv_submatrix_equiv, submatrix_one_equiv, hsm]
    change ν • (-(laplacian (b ^ m * N)).submatrix τ τ * (smoothing (b ^ m * N))⁻¹) + _ = _
    rw [hLap]
    rfl
  have hTt : Tᵀ.submatrix τ σ = Tᵀ := congrArg transpose hblock
  change (T * A⁻¹ * Tᵀ).submatrix σ σ + tau b m •
    (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix σ σ = _
  rw [← submatrix_mul_equiv _ _ σ τ σ, ← submatrix_mul_equiv _ _ σ τ τ, ← inv_submatrix_equiv,
    hA, hblock, hTt, submatrix_one_equiv]
  rfl

/-- Invariance of the mass derivative under the same relabeling. -/
public theorem stepA_massDirection_equiv (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N))
    (hblock : (blockAvg (b ^ m) N).submatrix σ τ = blockAvg (b ^ m) N)
    (hLap : (laplacian (b ^ m * N)).submatrix τ τ = laplacian (b ^ m * N))
    (ν t : ℝ) :
    (refInvDerivT b m N ν t).submatrix σ σ = refInvDerivT b m N ν t := by
  have hh (t' : ℝ) : ((refCov b m N ν t')⁻¹).submatrix σ σ = (refCov b m N ν t')⁻¹ := by
    rw [← inv_submatrix_equiv, stepA_reference_equiv σ τ hblock hLap]
  ext x y
  simp only [submatrix_apply, refInvDerivT, Matrix.of_apply]
  congr 1
  funext t'
  exact congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M x y) (hh t')

/-- The quadratic mass observable is invariant under a simultaneous
relabeling of its matrix entries. -/
public theorem stepA_massQuad_equiv (σ : TorusSite N ≃ TorusSite N) (ν t : ℝ)
    (hA : (refInvDerivT b m N ν t).submatrix σ σ = refInvDerivT b m N ν t) (φ : TorusField N) :
    massQuad b m N ν t (fun x => φ (σ x)) = massQuad b m N ν t φ := by
  unfold massQuad
  congr 1
  simp only [dotProduct, mulVec]
  have h (x y : TorusSite N) :
      refInvDerivT b m N ν t x y = refInvDerivT b m N ν t (σ x) (σ y) :=
    (congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M x y) hA).symm
  calc
    _ = ∑ x, φ (σ x) * ∑ y, refInvDerivT b m N ν t (σ x) (σ y) * φ (σ y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun y _ => congrArg (· * φ (σ y)) (h x y)
    _ = _ := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (σ.sum_comp
        (fun x => φ x * ∑ y, refInvDerivT b m N ν t x y * φ y))
      rw [σ.sum_comp (fun y => refInvDerivT b m N ν t (σ x) y * φ y)]

end Phi44.Proofs
