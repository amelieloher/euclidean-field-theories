module

public import SigmaModel.Proofs.Lift.InverseSource.Frame
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.MatrixError

/-!
# Spectral interval for the finite covariance

The angle comparison in L3955–L3967 and L4036–L4039 needs a positive
covariance interval uniform in the degree of the inverse-root polynomial.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftInverseSource

open Bg Matrix

private theorem invSqrtPolynomial_lower {c C x : ℝ} (hc : 0 < c) (hcx : c ≤ x)
    (hxC : x ≤ C) (N : ℕ) :
    (Real.sqrt C)⁻¹ ≤ invSqrtPolynomial C N x := by
  have hC := hc.trans_le (hcx.trans hxC)
  have hbase : 0 ≤ 1 - x / C := sub_nonneg.mpr ((div_le_one hC).mpr hxC)
  have hsum : 1 ≤ ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * (1 - x / C) ^ k := by
    have h := Finset.single_le_sum
      (f := fun k => invSqrtCoeff k * (1 - x / C) ^ k)
      (fun k _ => mul_nonneg (InverseSqrtPolynomial.proof.1 k).1.le (pow_nonneg hbase _))
      (Finset.mem_range.mpr (Nat.zero_lt_succ N) : 0 ∈ Finset.range (N + 1))
    simpa [invSqrtCoeff] using h
  unfold invSqrtPolynomial
  exact le_mul_of_one_le_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum

private theorem invSqrtMatrix_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (C : ℝ) (N : ℕ) (x : I → ℝ) :
    invSqrtMatrix C N (Matrix.diagonal x) =
      Matrix.diagonal (fun i => invSqrtPolynomial C N (x i)) := by
  let φ : (I → ℝ) →ₐ[ℝ] Matrix I I ℝ := Matrix.diagonalAlgHom (n := I) ℝ
  change invSqrtMatrix C N (φ x) = φ _
  have hbase : 1 - C⁻¹ • φ x = φ (1 - C⁻¹ • x) := by rw [map_sub, map_one, map_smul]
  calc
    _ = φ (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * invSqrtCoeff k) •
        (1 - C⁻¹ • x) ^ k) := by
      rw [invSqrtMatrix, map_sum, hbase]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_pow]
    _ = _ := by
      congr 1
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, invSqrtPolynomial, div_eq_inv_mul, Finset.mul_sum, mul_assoc]

private theorem diagonal_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    {c C : ℝ} {x : I → ℝ} (hx : ∀ i, c ≤ x i ∧ x i ≤ C) :
    MatrixInSpectralInterval c C (Matrix.diagonal x) := by
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (by simp [IsSelfAdjoint]), fun v => ?_⟩
  simp only [Matrix.mulVec_diagonal, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    change c * v i ^ 2 ≤ v i * (x i * v i)
    calc
      _ ≤ x i * v i ^ 2 := mul_le_mul_of_nonneg_right (hx i).1 (sq_nonneg _)
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro i _
    change v i * (x i * v i) ≤ C * v i ^ 2
    calc
      _ = x i * v i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hx i).2 (sq_nonneg _)

/-- On a fixed positive precision interval, all finite covariance polynomials
have the reciprocal spectral interval. -/
theorem covariance_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (H : Matrix I I ℝ)
    (hH : MatrixInSpectralInterval c C H) (s : ℝ) :
    MatrixInSpectralInterval C⁻¹ c⁻¹ (liftGaussianCov s C H) := by
  let U := hH.1.eigenvectorUnitary
  let x := hH.1.eigenvalues
  let R : Matrix I I ℝ := (U : Matrix I I ℝ)ᵀ
  have hR₁ : Rᵀ * R = 1 := by
    simpa only [R, Matrix.transpose_transpose, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self U
  have hR₂ : R * Rᵀ = 1 := by
    simpa only [R, Matrix.transpose_transpose, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self U
  have he : H = Rᵀ * Matrix.diagonal x * R := by
    simpa [R, x, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hH.1.spectral_theorem
  rw [he, covariance_conjugate s C _ R hR₁ hR₂]
  apply spectral_conjugate _ _ hR₁
  unfold liftGaussianCov
  rw [invSqrtMatrix_diagonal, Matrix.diagonal_mul_diagonal]
  apply diagonal_spectrum
  intro i
  have hi := InverseSqrtEstimates.eigenvalue_bounds hH i
  obtain ⟨_, _, _, _, _, h⟩ := InverseSqrtPolynomial.proof.2 c C hc hcC
  let p := invSqrtPolynomial C ⌈s ^ 2⌉₊ (x i)
  have hp := h ⌈s ^ 2⌉₊ (x i) hi.1 hi.2
  have hlo := invSqrtPolynomial_lower hc hi.1 hi.2 ⌈s ^ 2⌉₊
  have hC := hc.trans_le hcC
  change C⁻¹ ≤ p * p ∧ p * p ≤ c⁻¹
  have hinv (z : ℝ) (hz : 0 ≤ z) : (Real.sqrt z)⁻¹ ^ 2 = z⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hz]
  constructor
  · rw [← hinv C hC.le, ← pow_two]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hlo 2
  · rw [← pow_two]
    calc
      _ ≤ ((Real.sqrt (x i))⁻¹) ^ 2 := pow_le_pow_left₀ hp.1.le hp.2.1 2
      _ = (x i)⁻¹ := hinv _ (hc.le.trans hi.1)
      _ ≤ c⁻¹ := inv_anti₀ hc hi.1

end SigmaModel.LiftInverseSource
