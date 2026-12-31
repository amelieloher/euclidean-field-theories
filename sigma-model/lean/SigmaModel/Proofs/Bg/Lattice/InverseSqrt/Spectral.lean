module

public import SigmaModel.Statements.Bg.Lattice.InverseSqrtPolynomial
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Spectral estimates for the inverse-root polynomial
Diagonalization on the precision interval at L3906–L3910 and L3952–L3956.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.Bg.InverseSqrtEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eigenvalue_bounds {c C : ℝ} {H : Matrix ι ι ℝ}
    (h : MatrixInSpectralInterval c C H) (i : ι) :
    c ≤ h.1.eigenvalues i ∧ h.1.eigenvalues i ≤ C := by
  rcases h with ⟨hH, hquad⟩
  let v := hH.eigenvectorBasis i
  have hsq : ∑ j, v.ofLp j ^ 2 = 1 := by
    rw [← show ‖v‖ ^ 2 = ∑ j, v.ofLp j ^ 2 by
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]]
    rw [hH.eigenvectorBasis.orthonormal.norm_eq_one, one_pow]
  have hv := hquad v.ofLp
  change c * (∑ j, v.ofLp j ^ 2) ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) ∧
    v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) ≤ C * (∑ j, v.ofLp j ^ 2) at hv
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa [dotProduct, pow_two] using hsq
  have he : H *ᵥ v.ofLp = hH.eigenvalues i • v.ofLp := hH.mulVec_eigenvectorBasis i
  simpa only [hsq, he, dotProduct_smul, hvv, smul_eq_mul, mul_one] using hv

theorem norm_conj_diagonal_le (U : unitary (Matrix ι ι ℝ)) (f : ι → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) :
    ‖Unitary.conjStarAlgAut ℝ _ U (diagonal f)‖ ≤ K := by
  rw [Unitary.conjStarAlgAut_apply]
  change ‖(U : Matrix ι ι ℝ) * diagonal f * (star U : unitary (Matrix ι ι ℝ))‖ ≤ K
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hK).2 (by simpa [Real.norm_eq_abs] using hf)

theorem norm_shifted_le {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) {H : Matrix ι ι ℝ}
    (h : MatrixInSpectralInterval c C H) :
    ‖(1 - C⁻¹ • H : Matrix ι ι ℝ)‖ ≤ 1 - c / C := by
  have hHerm : H.IsHermitian := h.1
  let U := hHerm.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have hH : φ (diagonal hHerm.eigenvalues) = H := by
    simpa [φ, U, Function.comp_def] using hHerm.spectral_theorem.symm
  have hh : φ (diagonal (fun i => 1 - C⁻¹ * hHerm.eigenvalues i)) = 1 - C⁻¹ • H := by
    have hdiag : diagonal (fun i => 1 - C⁻¹ * hHerm.eigenvalues i) =
        1 - C⁻¹ • diagonal hHerm.eigenvalues := by
      rw [← diagonal_one', ← diagonal_smul, ← diagonal_sub]
      rfl
    rw [hdiag, map_sub, map_one, map_smul, hH]
  have hC := hc.trans_le hcC
  rw [← hh]
  refine norm_conj_diagonal_le U _ (sub_nonneg.mpr ((div_le_one hC).2 hcC)) fun i => ?_
  have ⟨hi, hi'⟩ := eigenvalue_bounds h i
  rw [← div_eq_inv_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hC).2 hi'))]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hi hC.le) 1

end SigmaModel.Bg.InverseSqrtEstimates
