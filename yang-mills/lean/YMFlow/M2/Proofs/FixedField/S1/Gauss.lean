module

public import Mathlib.Analysis.Matrix.PosDef
public import YMFlow.Lib.Gaussian.Gaussian03

/-!
# l.fixedfield, Step 1: the Gaussian integral of a positive definite quadratic form

`∫ exp(-½⟨y, H y⟩) dy = Z / √(det H)` with `Z = ∫ exp(-½|y|²)`, through a factorisation `H = CᵀC`,
`|det C| = √(det H)` (spectral theorem) and the linear change of variables of `GaussMat`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Gaussian (integral_comp_matCLM norm_matCLM_sq)

namespace YMFlow.M2.Proofs.FixedField.S1

open MeasureTheory Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A factorisation `H = CᵀC` of a positive definite matrix with `|det C| = √(det H)`. -/
theorem exists_factor {H : Matrix κ κ ℝ} (hH : H.PosDef) :
    ∃ C : Matrix κ κ ℝ, Cᵀ * C = H ∧ |C.det| = Real.sqrt H.det := by
  set U : Matrix κ κ ℝ := (hH.1.eigenvectorUnitary : Matrix κ κ ℝ)
  set ev := hH.1.eigenvalues
  have hspec : H = U * diagonal ev * Uᵀ := by
    have := hH.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, ev, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.1.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hev : ∀ i, 0 < ev i := hH.eigenvalues_pos
  set D : Matrix κ κ ℝ := diagonal fun i => Real.sqrt (ev i)
  refine ⟨D * Uᵀ, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, diagonal_transpose,
      diagonal_mul_diagonal, hspec]
    rw [← Matrix.mul_assoc]
    congr 2
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hev i).le)
  · have hdU : U.det * Uᵀ.det = 1 := by rw [← det_mul, hUU, det_one]
    have hdU' : |Uᵀ.det| = 1 := by
      rw [det_transpose] at hdU ⊢
      have : |U.det| ^ 2 = 1 := by rw [sq_abs, sq, hdU]
      nlinarith [abs_nonneg U.det, sq_nonneg (|U.det| - 1)]
    have hdH : H.det = ∏ i, ev i := by
      have := hH.1.det_eq_prod_eigenvalues
      simpa [ev] using this
    rw [det_mul, abs_mul, hdU', mul_one, det_diagonal, hdH, Real.sqrt_prod _ (fun i _ => (hev i).le)]
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]

/-- **The Gaussian integral.** -/
theorem integral_gauss_quad {H : Matrix κ κ ℝ} (hH : H.PosDef) :
    ∫ y : EuclideanSpace ℝ κ, Real.exp (-(1 / 2) * (y.ofLp ⬝ᵥ H *ᵥ y.ofLp)) =
      YMFlow.Lib.Gaussian.gZ (EuclideanSpace ℝ κ) / Real.sqrt H.det := by
  obtain ⟨C, hCH, hCd⟩ := exists_factor hH
  have hdet : C.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hCd
    have := Real.sqrt_pos.2 hH.det_pos
    linarith
  have hsq : ∀ y : EuclideanSpace ℝ κ, ‖YMFlow.Lib.Gaussian.matCLM C y‖ ^ 2 = y.ofLp ⬝ᵥ H *ᵥ y.ofLp := by
    intro y
    have := norm_matCLM_sq Cᵀ y
    rwa [transpose_transpose, hCH] at this
  have h := integral_comp_matCLM C hdet (fun x => Real.exp (-(1 / 2) * ‖x‖ ^ 2))
  simp only [hsq] at h
  rw [h, hCd, YMFlow.Lib.Gaussian.gZ, inv_mul_eq_div]

end YMFlow.M2.Proofs.FixedField.S1
