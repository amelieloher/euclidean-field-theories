module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# The matrix `𝒮` of a block

Paper `paper/phi44eps.tex`, lines 8108–8112 and 8336–8343. All matrices are convolutions with even kernels, so they are symmetric and commute; `𝒮` lies between `ρ/2` and `1` as a quadratic form, because the rows of
`1 - 𝒮 = D_{r,R} G_r` have the sum `(1-ρ) y_r ≤ 1 - ρ/2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44Eps.Proofs.GaussReduction

/-! ### Convolutions on a torus -/

section Conv

variable {N : ℕ} [NeZero N]

/-- The matrix of a convolution. -/
@[expose] def IsConv (A : Matrix (TorusSite N) (TorusSite N) ℝ) : Prop := ∀ x y, A x y = A (x - y) 0

/-- Convolutions commute. -/
theorem IsConv.mul_comm {A A' : Matrix (TorusSite N) (TorusSite N) ℝ} (h : IsConv A) (h' : IsConv A') : A * A' = A' * A := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (Equiv.subLeft (x + y)).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.subLeft_apply, h x, h' (x + y - z) y, h' x z, h z y, _root_.mul_comm]
  congr 2 <;> abel

theorem IsConv.mul {A A' : Matrix (TorusSite N) (TorusSite N) ℝ} (h : IsConv A) (h' : IsConv A') : IsConv (A * A') := by
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight y) fun z => A x z * A' z y]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.coe_addRight, h x (z + y), h (x - y) z, h' (z + y) y, add_sub_cancel_right]
  congr 2
  abel

omit [NeZero N] in
theorem isConv_one : IsConv (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := fun x y => by simp only [Matrix.one_apply, sub_eq_zero]

omit [NeZero N] in
theorem IsConv.sub {A A' : Matrix (TorusSite N) (TorusSite N) ℝ} (h : IsConv A) (h' : IsConv A') : IsConv (A - A') := fun x y => by
  rw [Matrix.sub_apply, Matrix.sub_apply, h x y, h' x y]

/-- The inverse of a convolution is a convolution. -/
theorem IsConv.inv {A : Matrix (TorusSite N) (TorusSite N) ℝ} (h : IsConv A) : IsConv A⁻¹ := by
  intro x y
  have h1 : A.submatrix (Equiv.addRight y) (Equiv.addRight y) = A := by
    ext u v
    rw [Matrix.submatrix_apply, Equiv.coe_addRight, h, h u v, add_sub_add_right_eq_sub]
  have h2 : A⁻¹.submatrix (Equiv.addRight y) (Equiv.addRight y) = A⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, h1]
  have h3 := congrFun (congrFun h2 (x - y)) 0
  have h4 : A⁻¹ (x - y + y) (0 + y) = A⁻¹ (x - y) 0 := h3
  rwa [sub_add_cancel, zero_add] at h4

end Conv

/-! ### Quadratic forms -/

/-- A symmetric matrix with nonnegative entries whose rows have sums of at most `q` is at most `q`. -/
private theorem posSemidef_of_rows {X : Type*} [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} (hs : Qᵀ = Q) (hQ : ∀ x y, 0 ≤ Q x y) {q : ℝ} (hq : ∀ x, ∑ y, Q x y ≤ q) :
    (q • (1 : Matrix X X ℝ) - Q).PosSemidef := by
  have hs' (x y : X) : Q x y = Q y x := congrFun (congrFun hs y) x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul]
    have h1 : c ⬝ᵥ (Q *ᵥ c) ≤ ∑ x, ∑ y, Q x y * ((c x ^ 2 + c y ^ 2) / 2) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h2 := mul_nonneg (hQ x y) (sq_nonneg (c x - c y))
      nlinarith
    have h3 : ∑ x, ∑ y, Q x y * ((c x ^ 2 + c y ^ 2) / 2) = ∑ x, (∑ y, Q x y) * c x ^ 2 := by
      have h4 : ∑ x, ∑ y, Q x y * c y ^ 2 = ∑ x, ∑ y, Q x y * c x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs']
      have h5 : ∑ x, ∑ y, Q x y * ((c x ^ 2 + c y ^ 2) / 2) = (∑ x, ∑ y, Q x y * c x ^ 2 + ∑ x, ∑ y, Q x y * c y ^ 2) / 2 := by
        simp only [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [h5, h4, add_self_div_two]
      simp only [Finset.sum_mul]
    have h6 : c ⬝ᵥ c = ∑ x, c x ^ 2 := Finset.sum_congr rfl fun x _ => by ring
    rw [h6, Finset.mul_sum]
    exact h1.trans (h3.trans_le (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hq x) (sq_nonneg _)))

/-! ### The matrices of a block -/

variable {B : UpperBlock}

theorem isConv_D (B : UpperBlock) : IsConv B.D := BlockSymbol.D_apply B

theorem isConv_G (B : UpperBlock) : IsConv (B.G 0) := BlockSymbol.G_apply B

theorem isConv_S (B : UpperBlock) : IsConv B.S := isConv_one.sub ((isConv_D B).mul (isConv_G B))

theorem G_transpose (B : UpperBlock) (k : B.Fld) : (B.G k)ᵀ = B.G k := Matrix.ext fun x y => Transport.G_symm B k y x

theorem S_transpose (hB : B.IsContractive) : B.Sᵀ = B.S := by
  rw [UpperBlock.S, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, G_transpose, Transport.D_transpose hB, (isConv_G B).mul_comm (isConv_D B)]

/-- The entries of `1 - 𝒮`. -/
theorem one_sub_S (B : UpperBlock) : 1 - B.S = B.D * B.G 0 := sub_sub_cancel _ _

theorem one_sub_S_nonneg (hB : B.IsContractive) (x y : TorusSite B.N) : 0 ≤ (1 - B.S) x y := by
  rw [one_sub_S]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (Transport.D_nonneg hB x z) (Transport.G_nonneg hB 0 z y)

private theorem G_posSemidef (hB : B.IsContractive) : (B.G 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G_transpose]
  · have hP : IsProbabilityMeasure (B.law 0) := Transport.isProbabilityMeasure_law hB 0
    have hL (z : TorusSite B.N) : MemLp (fun φ : B.Fld => φ z) 2 (B.law 0) := FieldCovariance.memLp_apply hB.ferroParam.1 _ _ _ z
    have h1 : c ⬝ᵥ (B.G 0 *ᵥ c) = cov[fun φ : B.Fld => ∑ x, c x * φ x, fun φ : B.Fld => ∑ x, c x * φ x; B.law 0] := by
      rw [covariance_fun_sum_fun_sum (fun x => (hL x).const_mul _) fun x => (hL x).const_mul _]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, covariance_const_mul_left, covariance_const_mul_right]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        change c x * (cov[fun φ : B.Fld => φ x, fun φ => φ y; B.law 0] * c y) = _
        ring
    rw [star_trivial, h1, covariance_self (memLp_finsetSum _ fun x _ => (hL x).const_mul _).aestronglyMeasurable.aemeasurable]
    exact variance_nonneg _ _

open scoped MatrixOrder in
/-- `𝒮 ≤ 1`. -/
theorem one_sub_S_posSemidef (hB : B.IsContractive) : (1 - B.S).PosSemidef := by
  rw [one_sub_S]
  exact Matrix.nonneg_iff_posSemidef.1 (Commute.mul_nonneg (a := B.D) (b := B.G 0) (Transport.D_posDef hB).posSemidef.nonneg (G_posSemidef hB).nonneg ((isConv_D B).mul_comm (isConv_G B)))

/-- The rows of `1 - 𝒮`. -/
theorem one_sub_S_row (hB : B.IsContractive) (x : TorusSite B.N) : ∑ y, (1 - B.S) x y = (1 - B.ρ) * B.y := by
  rw [one_sub_S]
  simp only [Matrix.mul_apply]
  have h1 (z : TorusSite B.N) : ∑ y, B.G 0 z y = ∑ y, B.G 0 0 y := by
    have h2 (y : TorusSite B.N) : B.G 0 z y = B.G 0 0 (y - z) := by
      rw [Transport.G_symm B 0 z y, Transport.G_symm B 0 0 (y - z), isConv_G B y z]
    simp only [h2]
    exact (Equiv.subRight z).sum_comp fun y => B.G 0 0 y
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h1]
  rw [← Finset.sum_mul, Transport.D_row_sum hB, mul_assoc]
  rfl

/-- `ρ/2 ≤ 𝒮`. -/
theorem S_sub_posSemidef (hB : B.IsContractive) (hy : (1 - B.ρ) * B.y ≤ 1 - B.ρ / 2) : (B.S - (B.ρ / 2) • (1 : B.Mat)).PosSemidef := by
  have h := posSemidef_of_rows (Q := 1 - B.S) (by rw [Matrix.transpose_sub, Matrix.transpose_one, S_transpose hB]) (one_sub_S_nonneg hB) fun x => (one_sub_S_row hB x).trans_le hy
  have e : (1 - B.ρ / 2) • (1 : B.Mat) - (1 - B.S) = B.S - (B.ρ / 2) • (1 : B.Mat) := by
    rw [sub_smul, one_smul]
    abel
  rwa [e] at h

end Phi44Eps.Proofs.GaussReduction
