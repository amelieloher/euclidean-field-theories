module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Resolvent.PF1

/-!
# Spectral facts on `4 × 4` Hermitian matrices (x.linearsolution, step 5 of the notes)

* `vsq v = Σ_i |v_i|²`;
* `vsq_aeval_le`: `|P(M)x|² ≤ ε²|x|²` when `|P(λ)| ≤ ε` at every eigenvalue `λ` of a Hermitian `M` whose
  eigenvector is not orthogonal to `x`;
* `eig_ge`: an eigenvector of `M` not orthogonal to `x ⊥ h` has eigenvalue `≥ a` when `M h = 0` and `M ≥ a` on
  `h^⊥`;
* `eig_pow_le`: an eigenvalue `μ` of `M` has `μ^{2n} ≤ Σ_i |Mⁿ e_i|²`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped ComplexOrder

namespace YMFlow.M456.Proofs.LinearSolution

/-- `(M y)·b̄ = μ (y·b̄)` for an eigenvector `b` of a Hermitian `M`. -/
private theorem dot_mulVec_eigen {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) {b : Dir → ℂ} {μ : ℝ}
    (hb : M *ᵥ b = (μ : ℂ) • b) (y : Dir → ℂ) :
    (M *ᵥ y) ⬝ᵥ star b = (μ : ℂ) * (y ⬝ᵥ star b) := by
  rw [dotProduct_comm, dotProduct_mulVec]
  have h1 : star b ᵥ* M = (μ : ℂ) • star b := by
    conv_lhs => rw [← hM.eq]
    rw [← star_mulVec, hb, star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [h1, smul_dotProduct, dotProduct_comm, smul_eq_mul]

/-- `(P(M) y)·b̄ = P(μ)(y·b̄)` for an eigenvector `b` of a Hermitian `M`. -/
theorem dot_aeval_eigen {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) {b : Dir → ℂ} {μ : ℝ}
    (hb : M *ᵥ b = (μ : ℂ) • b) (P : ℝ[X]) (y : Dir → ℂ) :
    (aeval M P *ᵥ y) ⬝ᵥ star b = ((P.eval μ : ℝ) : ℂ) * (y ⬝ᵥ star b) := by
  induction P using Polynomial.induction_on generalizing y with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, smul_dotProduct, eval_C]
    rw [Complex.real_smul]
  | add p q hp hq =>
    rw [map_add, add_mulVec, add_dotProduct, hp, hq, eval_add]; push_cast; ring
  | monomial n a ih =>
    have e : aeval M (C a * X ^ (n + 1)) = aeval M (C a * X ^ n) * M := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e, ← mulVec_mulVec, ih, dot_mulVec_eigen hM hb]
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    push_cast; ring

/-- `|P(M)x|² ≤ ε²|x|²` when `|P(λ_i)| ≤ ε` at the eigenvalues whose eigenvectors are not orthogonal to `x`. -/
theorem vsq_aeval_le {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) (P : ℝ[X]) (x : Dir → ℂ) {ε : ℝ}
    (h : ∀ i, x ⬝ᵥ star ⇑(hM.eigenvectorBasis i) ≠ 0 → |P.eval (hM.eigenvalues i)| ≤ ε) :
    Lib.Resolvent.vsq (aeval M P *ᵥ x) ≤ ε ^ 2 * Lib.Resolvent.vsq x := by
  set b := hM.eigenvectorBasis
  rw [← Lib.Resolvent.vsq_toLp, ← Lib.Resolvent.vsq_toLp, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dot_aeval_eigen hM (hM.mulVec_eigenvectorBasis i), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs]
  by_cases h0 : x ⬝ᵥ star ⇑(b i) = 0
  · have : x ⬝ᵥ star (WithLp.ofLp (b i)) = 0 := h0
    rw [this, norm_zero]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) (h i h0) 2

end YMFlow.M456.Proofs.LinearSolution
