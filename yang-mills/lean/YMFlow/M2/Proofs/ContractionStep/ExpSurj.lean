module

public import YMFlow.Defs.Group
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
import YMFlow.Lib.SUChart.SUChart04

/-!
# p.contraction: the exponential map of `𝔰𝔲(N)` is onto `SU(N)`

Mathlib has no unitary diagonalisation of normal matrices; the continuous functional calculus of the
C⋆-algebra of matrices (operator norm) gives a skew-Hermitian logarithm `X₀ = cfc (I·arg) U` (the spectrum is
finite, so every function is continuous on it). Its trace is in `2πiℤ`; a rank one projection onto an
eigenvector of `X₀` corrects it to `0`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ}

local instance instCStarMat : CStarAlgebra (Matrix (Fin N) (Fin N) ℂ) where

/-- The exponential of a scalar matrix. -/
theorem exp_smul_one (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin N) (Fin N) ℂ)) = NormedSpace.exp c • 1 := by
  have h : c • (1 : Matrix (Fin N) (Fin N) ℂ) = diagonal fun _ => c := by
    ext i j; by_cases hij : i = j <;> simp [hij, one_apply]
  rw [h, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, one_apply, Pi.coe_exp]

/-- The exponential of the trace of a logarithm of a matrix of determinant one is one. -/
theorem exp_trace_eq_one (hN : 0 < N) (X : Matrix (Fin N) (Fin N) ℂ)
    (hdet : (NormedSpace.exp X).det = 1) : Complex.exp X.trace = 1 := by
  set c : ℂ := X.trace / N
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htr : (X - c • 1).trace = 0 := by
    simp [c, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hNc]
  have h1 := det_exp_smul (X - c • 1) htr 1
  rw [one_smul, sub_eq_add_neg, Matrix.exp_add_of_commute _ _ ((Commute.one_right X).smul_right _).neg_right,
    ← neg_smul, exp_smul_one, Matrix.det_mul, hdet, one_mul, Matrix.det_smul, det_one, mul_one,
    ← Complex.exp_eq_exp_ℂ, Fintype.card_fin, ← Complex.exp_nat_mul] at h1
  have h2 : (N : ℂ) * -c = -X.trace := by simp [c]; field_simp
  rw [h2, Complex.exp_neg, inv_eq_one] at h1
  exact h1

/-- A skew-Hermitian matrix has an eigenvector, with an imaginary eigenvalue. -/
theorem exists_eigvec_skew (hN : 0 < N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : star X = -X) :
    ∃ (v : Fin N → ℂ) (μ : ℂ), v ≠ 0 ∧ X *ᵥ v = μ • v ∧ star μ = -μ := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hXv : X *ᵥ v = μ • v := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    simpa [Matrix.toLin'_apply] using this
  refine ⟨v, μ, hv.2, hXv, ?_⟩
  set s : ℂ := star v ⬝ᵥ v
  have hs0 : s ≠ 0 := by
    simpa [s] using (dotProduct_star_self_eq_zero (v := v)).not.2 hv.2
  have h1 : star v ⬝ᵥ (X *ᵥ v) = μ * s := by rw [hXv, dotProduct_smul, smul_eq_mul]
  have h2 : star (star v ⬝ᵥ (X *ᵥ v)) = -(star v ⬝ᵥ (X *ᵥ v)) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec,
      ← star_eq_conjTranspose, hX, neg_mulVec, dotProduct_neg]
  have hss : star s = s := by rw [← star_dotProduct_star, star_star]
  rw [h1, star_mul', hss] at h2
  have := mul_right_cancel₀ hs0 (h2.trans (neg_mul _ _).symm)
  exact this

/-- `exp (c P) = 1` for a self-adjoint idempotent `P` and `exp c = 1`. -/
theorem exp_smul_proj {P : Matrix (Fin N) (Fin N) ℂ} (hsa : star P = P) (hid : P * P = P) {c : ℂ}
    (hc : Complex.exp c = 1) : NormedSpace.exp (c • P) = 1 := by
  haveI : IsStarNormal P := ⟨by rw [hsa]⟩
  have hspec : spectrum ℂ P ⊆ {0, 1} :=
    (isIdempotentElem_iff_spectrum_subset ℂ P (p := IsStarNormal) inferInstance).1 hid
  have hfin : (spectrum ℂ P).Finite := Matrix.finite_spectrum P
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul (hf := (hfin.image _).continuousOn _)]
  rw [← cfc_const_one ℂ P]
  refine cfc_congr fun z hz => ?_
  rcases hspec hz with h | h
  · simp [Set.mem_singleton_iff.1 h]
  · simp [Set.mem_singleton_iff.1 h, ← Complex.exp_eq_exp_ℂ, hc]

/-- **The exponential map `𝔰𝔲(N) → SU(N)` is onto.** -/
theorem expSU_surjective : Function.Surjective (expSU (N := N)) := by
  intro U
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) ∈ unitary _ := (mem_specialUnitaryGroup_iff.1 U.2).1
  have hdet : (U : Matrix (Fin N) (Fin N) ℂ).det = 1 := (mem_specialUnitaryGroup_iff.1 U.2).2
  obtain ⟨X₀, hX₀s, hX₀e⟩ := Lib.SUChart.exists_skew_exp _ hU
  have htr := exp_trace_eq_one hN X₀ (by rw [hX₀e]; exact hdet)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 htr
  obtain ⟨v, μ, hv0, hXv, hμ⟩ := exists_eigvec_skew hN X₀ hX₀s
  set s : ℂ := star v ⬝ᵥ v
  have hs0 : s ≠ 0 := by
    simpa [s] using (dotProduct_star_self_eq_zero (v := v)).not.2 hv0
  have hss : star s = s := by rw [← star_dotProduct_star, star_star]
  set P : Matrix (Fin N) (Fin N) ℂ := s⁻¹ • vecMulVec v (star v)
  have hPid : P * P = P := by
    simp only [P, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rw [← smul_assoc, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hPsa : star P = P := by
    simp only [P, star_smul, star_inv₀, hss, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]
  have hPtr : P.trace = 1 := by
    simp only [P, trace_smul, trace_vecMulVec, smul_eq_mul]
    rw [dotProduct_comm]; exact inv_mul_cancel₀ hs0
  have hcomm : Commute X₀ P := by
    have h1 : X₀ * vecMulVec v (star v) = μ • vecMulVec v (star v) := by
      rw [mul_vecMulVec, hXv, smul_vecMulVec]
    have h2 : vecMulVec v (star v) * X₀ = μ • vecMulVec v (star v) := by
      have : star v ᵥ* X₀ = μ • star v := by
        have h3 : star (X₀ᴴ *ᵥ v) = star v ᵥ* X₀ := by rw [star_mulVec, conjTranspose_conjTranspose]
        rw [← h3, ← star_eq_conjTranspose, hX₀s, neg_mulVec, hXv, star_neg, star_smul, hμ, neg_smul,
          neg_neg]
      rw [vecMulVec_mul, this, vecMulVec_smul]
    show X₀ * P = P * X₀
    simp only [P, mul_smul_comm, smul_mul_assoc, h1, h2]
  set c : ℂ := -X₀.trace
  have hc : Complex.exp c = 1 := by rw [Complex.exp_neg, htr, inv_one]
  have hcs : star c = -c := by
    simp only [c, hn, star_neg, star_mul', star_intCast, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  set X : Matrix (Fin N) (Fin N) ℂ := X₀ + c • P
  have hXs : star X = -X := by
    simp only [X, star_add, star_smul, hX₀s, hPsa, hcs, neg_add, neg_smul]
  have hXt : X.trace = 0 := by
    simp only [X, trace_add, trace_smul, hPtr, smul_eq_mul, mul_one, c, add_neg_cancel]
  have hXe : NormedSpace.exp X = U := by
    rw [Matrix.exp_add_of_commute _ _ (hcomm.smul_right c), exp_smul_proj hPsa hPid hc, mul_one, hX₀e]
  refine ⟨⟨X, hXs, hXt⟩, Subtype.ext ?_⟩
  exact hXe

end YMFlow.M2.Proofs.ContractionStep
