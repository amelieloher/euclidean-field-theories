module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Diagonalisation of a symmetric matrix that acts on vectors of a Hilbert space

A symmetric matrix `S` with `a ≤ S ≤ 1` has an orthogonal matrix `V` of eigenvectors with eigenvalues in `[a,1]`. Here the matrices act on the index of a finite family of vectors of a real
Hilbert space (paper `paper/phi44eps.tex`, lines 8316–8343).
-/

public section

open Matrix

namespace Phi44Eps.Proofs.MatrixResolvent

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `V` is an orthogonal matrix whose columns are eigenvectors of `S`, with the eigenvalues `s j`. -/
structure IsDiagonalisation (S V : Matrix Y Y ℝ) (s : Y → ℝ) : Prop where
  col : ∀ j k, ∑ x, V x j * V x k = if j = k then 1 else 0
  row : ∀ x y, ∑ j, V x j * V y j = if x = y then 1 else 0
  apply : ∀ x y, S x y = ∑ j, V x j * s j * V y j
  exp_apply : ∀ (t : ℝ) (x y : Y), NormedSpace.exp (-t • S) x y = ∑ j, V x j * Real.exp (-s j * t) * V y j

private theorem mul_diagonal_mul_star_apply (V : Matrix Y Y ℝ) (d : Y → ℝ) (x y : Y) : (V * diagonal d * star V) x y = ∑ j, V x j * d j * V y j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]

theorem exists_isDiagonalisation {S : Matrix Y Y ℝ} {a : ℝ} (h₀ : (S - a • (1 : Matrix Y Y ℝ)).PosSemidef) (h₁ : (1 - S).PosSemidef) :
    ∃ V s, IsDiagonalisation S V s ∧ ∀ j, a ≤ s j ∧ s j ≤ 1 := by
  have hS : S.IsHermitian := by
    have h := (Matrix.isHermitian_one (n := Y) (α := ℝ)).sub h₁.isHermitian
    rwa [sub_sub_cancel] at h
  let V : Matrix Y Y ℝ := hS.eigenvectorUnitary
  have hV₁ : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV₂ : V * star V = 1 := Unitary.coe_mul_star_self _
  have hSV : S = V * diagonal hS.eigenvalues * star V := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hq (j : Y) : ∑ x, V x j * V x j = 1 := by
    have h := congrFun (congrFun hV₁ j) j
    simpa [Matrix.mul_apply, Matrix.star_apply] using h
  have hS' (j : Y) : (fun x => V x j) ⬝ᵥ (S *ᵥ fun x => V x j) = hS.eigenvalues j := by
    have h : (S *ᵥ fun x => V x j) = hS.eigenvalues j • fun x => V x j := hS.mulVec_eigenvectorBasis j
    rw [h, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, hq, mul_one]
  have hone (j : Y) : (fun x => V x j) ⬝ᵥ (fun x => V x j) = 1 := hq j
  refine ⟨V, hS.eigenvalues, ⟨fun j k => ?_, fun x y => ?_, fun x y => ?_, fun t x y => ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · have h := congrFun (congrFun hV₁ j) k
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  · have h := congrFun (congrFun hV₂ x) y
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  · exact (congrFun (congrFun hSV x) y).trans (mul_diagonal_mul_star_apply V _ x y)
  · have hinv : V⁻¹ = star V := Matrix.inv_eq_right_inv hV₂
    have hu : IsUnit V := IsUnit.of_mul_eq_one _ hV₂
    have h : -t • S = V * diagonal (fun j => -hS.eigenvalues j * t) * V⁻¹ := by
      have hd : diagonal (fun j => -hS.eigenvalues j * t) = -t • diagonal hS.eigenvalues := by
        rw [← diagonal_smul]
        congr 1
        funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul, ← hSV]
    rw [h, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv, mul_diagonal_mul_star_apply]
    simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  · have h := h₀.dotProduct_mulVec_nonneg fun x => V x j
    rw [star_trivial, sub_mulVec, dotProduct_sub, hS', smul_mulVec, one_mulVec, dotProduct_smul, hone, smul_eq_mul, mul_one] at h
    linarith
  · have h := h₁.dotProduct_mulVec_nonneg fun x => V x j
    rw [star_trivial, sub_mulVec, dotProduct_sub, hS', one_mulVec, hone] at h
    linarith

namespace IsDiagonalisation

variable {S V : Matrix Y Y ℝ} {s : Y → ℝ} (h : IsDiagonalisation S V s)

include h

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The coordinates in the basis of eigenvectors determine the vector. -/
theorem sum_coord (g : Y → E) (x : Y) : ∑ j, V x j • ∑ y, V y j • g y = g x := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.row, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The coordinates of a combination of the eigenvectors. -/
theorem coord_sum (b : Y → E) (j : Y) : ∑ x, V x j • ∑ k, V x k • b k = b j := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.col, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `S` acts on a combination of the eigenvectors through its eigenvalues. -/
theorem sum_smul (b : Y → E) (x : Y) : ∑ y, S x y • ∑ j, V y j • b j = ∑ j, V x j • s j • b j := by
  have e (y : Y) : S x y • ∑ j, V y j • b j = ∑ k, (V x k * s k) • V y k • ∑ j, V y j • b j := by
    rw [h.apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h.coord_sum, mul_smul]

/-- `S` acts on a vector through its coordinates. -/
theorem sum_smul_eq (g : Y → E) (x : Y) : ∑ y, S x y • g y = ∑ j, V x j • s j • ∑ y, V y j • g y := by
  rw [← h.sum_smul]
  simp only [h.sum_coord]

theorem sum_exp_smul (t : ℝ) (g : Y → E) (x : Y) : ∑ y, NormedSpace.exp (-t • S) x y • g y = ∑ j, V x j • Real.exp (-s j * t) • ∑ y, V y j • g y := by
  simp only [h.exp_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_assoc]
  rw [Finset.sum_comm]

end Module

/-- Parseval's identity. -/
theorem sum_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : Y → H) : ∑ x, ‖∑ j, V x j • b j‖ ^ 2 = ∑ j, ‖b j‖ ^ 2 := by
  have e (x : Y) : ‖∑ j, V x j • b j‖ ^ 2 = ∑ j, inner ℝ (b j) (V x j • ∑ k, V x k • b k) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← inner_sum, h.coord_sum, real_inner_self_eq_norm_sq]

/-- A bound for every eigenvalue is a bound for the vector. -/
theorem sum_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : ℝ} (g : Y → H) (b : Y → H) (hb : ∀ j, ‖b j‖ ≤ C * ‖∑ y, V y j • g y‖) :
    ∑ x, ‖∑ j, V x j • b j‖ ^ 2 ≤ C ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
  have hg : ∑ x, ‖g x‖ ^ 2 = ∑ j, ‖∑ y, V y j • g y‖ ^ 2 := by
    rw [← h.sum_norm_sq fun j => ∑ y, V y j • g y]
    simp only [h.sum_coord]
  rw [h.sum_norm_sq, hg, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2

end IsDiagonalisation

end Phi44Eps.Proofs.MatrixResolvent
