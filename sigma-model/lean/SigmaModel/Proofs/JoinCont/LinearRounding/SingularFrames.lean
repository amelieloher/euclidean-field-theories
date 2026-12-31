module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Orthonormal coordinates for `JoinContLinearRounding`, P2:L4146–4152. -/

public section

namespace SigmaModel.JoinContLinearRounding

noncomputable section

/-- An injective real endomorphism is diagonal with positive entries in a source
orthonormal basis and its image under an isometry. -/
theorem exists_singularFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (A : E →ₗ[ℝ] E) (hA : Function.Injective A) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (O : E ≃ₗᵢ[ℝ] E) (s : Fin n → ℝ),
      (∀ i, 0 < s i) ∧ ∀ i, A (b i) = s i • O (b i) := by
  classical
  let h := A.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis hn
  let s : Fin n → ℝ := fun i => ‖A (b i)‖
  have hs (i : Fin n) : 0 < s i := by
    exact norm_pos_iff.mpr fun hi => (b.orthonormal.ne_zero i) (hA (hi.trans A.map_zero.symm))
  let v : Fin n → E := fun i => (s i)⁻¹ • A (b i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (by rfl : i = i), real_inner_self_eq_norm_sq]
      change ‖(s i)⁻¹ • A (b i)‖ ^ 2 = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs i))]
      change ((s i)⁻¹ * s i) ^ 2 = 1
      rw [inv_mul_cancel₀ (hs i).ne', one_pow]
    · have he : LinearMap.adjoint A (A (b j)) = h.eigenvalues hn j • b j :=
        h.apply_eigenvectorBasis hn j
      have hinner : inner ℝ (A (b i)) (A (b j)) = 0 := by
        rw [← A.adjoint_inner_right, he, real_inner_smul_right, b.orthonormal.inner_eq_zero hij,
          mul_zero]
      simp [v, hij, real_inner_smul_left, real_inner_smul_right, hinner]
  let f := b.toBasis.constr ℝ v
  have hf (i : Fin n) : f (b i) = v i := b.toBasis.constr_basis ℝ v i
  let O := (f.isometryOfOrthonormal (by simp)
    (by simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, hf] using hv :
      Orthonormal ℝ (f ∘ b.toBasis))).toLinearIsometryEquiv rfl
  refine ⟨b, O, s, hs, fun i => ?_⟩
  change A (b i) = s i • f (b i)
  rw [hf, smul_inv_smul₀ (hs i).ne']

end

end SigmaModel.JoinContLinearRounding
