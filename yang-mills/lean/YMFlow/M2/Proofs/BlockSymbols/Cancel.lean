module

public import YMFlow.M2.Proofs.BlockSymbols.OrthSum

/-!
# x.blocksymbols, helper: `P𝒳ʰP = 0` (11:376-378)

At `k = 0` and `t = 0` the symbol `A` of `𝒜_ϑ` satisfies `A A N = 1` with `N = (1-ϑ) + ϑ(𝒜𝒜*)⁻¹`, and the
`ϑ`-derivative `A'` of `A` satisfies the derivative of this identity, `A'AN + AA'N + AAN' = 0` with `N' = (𝒜𝒜*)⁻¹ - 1`.
Then `N' = -A⁻¹(𝒳 + 𝒳*)A⁻¹` with `𝒳 = A⁻¹A'` (`deriv_inv_sq`), so `⟨v, N'v⟩ = 0` (that is `|𝒜⁻¹v| = |v|`, 11:376)
gives `⟨A⁻¹v, (𝒳 + 𝒳*)A⁻¹v⟩ = 0` (`form_zero`); a Hermitian form vanishing on a subspace vanishes on pairs of
its vectors (`polar_zero`), hence `P𝒳ʰP = 0` for the projection `P` onto `A⁻¹𝔳`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inverse of a Hermitian matrix is Hermitian. -/
theorem isHermitian_inv_of {A Ainv : Matrix ι ι ℂ} (hA : A.IsHermitian) (h1 : A * Ainv = 1) :
    Ainvᴴ = Ainv := by
  have h3 : Ainvᴴ * A = 1 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hA.eq, conjTranspose_one] at this
  calc Ainvᴴ = Ainvᴴ * (A * Ainv) := by rw [h1, Matrix.mul_one]
    _ = (Ainvᴴ * A) * Ainv := by rw [Matrix.mul_assoc]
    _ = Ainv := by rw [h3, Matrix.one_mul]

omit [DecidableEq ι] in
/-- A sesquilinear form vanishing on a subspace vanishes on pairs of its vectors (polarization). -/
theorem polar_zero (H : Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ))
    (hW : ∀ w ∈ W, star w ⬝ᵥ (H *ᵥ w) = 0) {w₁ w₂ : ι → ℂ} (h1 : w₁ ∈ W) (h2 : w₂ ∈ W) :
    star w₁ ⬝ᵥ (H *ᵥ w₂) = 0 := by
  set a := star w₁ ⬝ᵥ (H *ᵥ w₂)
  set b := star w₂ ⬝ᵥ (H *ᵥ w₁)
  have z1 := hW w₁ h1
  have z2 := hW w₂ h2
  have hs := hW _ (W.add_mem h1 h2)
  have hi := hW _ (W.add_mem h1 (W.smul_mem Complex.I h2))
  have e1 : star (w₁ + w₂) ⬝ᵥ (H *ᵥ (w₁ + w₂)) =
      star w₁ ⬝ᵥ (H *ᵥ w₁) + a + b + star w₂ ⬝ᵥ (H *ᵥ w₂) := by
    simp only [a, b, star_add, mulVec_add, dotProduct_add, add_dotProduct]; ring
  have e2 : star (w₁ + Complex.I • w₂) ⬝ᵥ (H *ᵥ (w₁ + Complex.I • w₂)) =
      star w₁ ⬝ᵥ (H *ᵥ w₁) + Complex.I * a - Complex.I * b + star w₂ ⬝ᵥ (H *ᵥ w₂) := by
    simp only [a, b, star_add, mulVec_add, dotProduct_add, add_dotProduct, star_smul, mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]; ring
  rw [e1, z1, z2] at hs
  rw [e2, z1, z2] at hi
  have hb : b = -a := by linear_combination hs
  rw [hb] at hi
  have : (2 * Complex.I) * a = 0 := by linear_combination hi
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact h

end YMFlow.M2.Proofs.BlockSymbols
