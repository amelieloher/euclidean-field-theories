module

public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Scalar
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Spectral
public import Mathlib.Algebra.Order.Star.Real

/-! # InverseSqrtMatrixError
The scalar approximation on the precision interval of L3906–L3910 and L3952–L3956.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.Bg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inverseSqrt_map (ψ : (ι → ℝ) →ₐ[ℝ] Matrix ι ι ℝ)
    (f : ι → ℝ) (C : ℝ) (N : ℕ) :
    invSqrtMatrix C N (ψ f) = ψ (fun i => invSqrtPolynomial C N (f i)) := by
  have hbase : 1 - C⁻¹ • ψ f = ψ (1 - C⁻¹ • f) := by
    rw [map_sub, map_one, map_smul]
  calc
    _ = ψ (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * invSqrtCoeff k) •
        (1 - C⁻¹ • f) ^ k) := by
      rw [invSqrtMatrix, map_sum, hbase]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_pow]
    _ = _ := by
      congr 1
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, invSqrtPolynomial, div_eq_inv_mul, Finset.mul_sum, mul_assoc]

private theorem posDef_conjDiagonal (U : unitary (Matrix ι ι ℝ)) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : (Unitary.conjStarAlgAut ℝ _ U (diagonal f)).PosDef := by
  rw [Unitary.conjStarAlgAut_apply]
  have hU : Function.Injective (fun v => v ᵥ* (U : Matrix ι ι ℝ)) := by
    intro v w hvw
    have h := congrArg (fun y => y ᵥ* star (U : Matrix ι ι ℝ)) hvw
    have hU' : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 :=
      Unitary.coe_mul_star_self U
    simpa only [vecMul_vecMul, hU', vecMul_one] using h
  exact (posDef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same hU

private theorem sum_sq_mulVec_le (A : Matrix ι ι ℝ) {K : ℝ}
    (hA : ‖A‖ ≤ K) (v : ι → ℝ) :
    (∑ i, ((A *ᵥ v) i) ^ 2) ≤ K ^ 2 * ∑ i, v i ^ 2 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h := (A.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h'
  simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, x] using h'

theorem InverseSqrtMatrixError.proof : InverseSqrtMatrixError.Stmt := by
  intro c C hc hcC
  obtain ⟨K, ρ, hK, hρ, hρ', hscalar⟩ := InverseSqrtPolynomial.proof.2 c C hc hcC
  refine ⟨K, ρ, hK, hρ, hρ', ?_⟩
  intro ι _ _ H h N R
  have hHerm : H.IsHermitian := h.1
  let U := hHerm.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  let ψ := φ.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := ι) ℝ)
  let eigenvalues := hHerm.eigenvalues
  let p := fun i => invSqrtPolynomial C N (eigenvalues i)
  have hψ (f : ι → ℝ) : ψ f = φ (diagonal f) := rfl
  have hH : H = ψ eigenvalues := by
    simpa [hψ, φ, U, eigenvalues, Function.comp_def] using hHerm.spectral_theorem
  have hR : R = ψ p := by
    dsimp only [R]
    rw [hH]
    exact inverseSqrt_map ψ eigenvalues C N
  have hp (i : ι) := hscalar N (eigenvalues i)
    (InverseSqrtEstimates.eigenvalue_bounds h i).1 (InverseSqrtEstimates.eigenvalue_bounds h i).2
  refine ⟨?_, ?_⟩
  · rw [hR, hψ]
    exact posDef_conjDiagonal U p fun i => (hp i).1
  · intro v
    refine sum_sq_mulVec_le _ ?_ v
    rw [hH, hR, ← map_mul ψ, ← map_mul ψ, ← map_one ψ, ← map_sub ψ, hψ]
    refine InverseSqrtEstimates.norm_conj_diagonal_le U _ (by positivity) fun i => ?_
    simpa only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, ← pow_two, Pi.pow_apply, p]
      using (hp i).2.2

end SigmaModel.Bg
