module

public import SigmaModel.Statements.Bg.Gauss.GaussianAlgebra

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian matrix identities

Tangent inverse and determinant (L1107–L1114, L1132–L1135), stationary square
(L1137–L1141), block square and variance (L779–L780, L899–L905), and pinned
determinant (L3159–L3177).
-/

public section

open Matrix

namespace SigmaModel.Bg

section Tangent

variable {m t r : Type*} [Fintype m] [DecidableEq m] [Fintype t] [DecidableEq t]
  [Fintype r] [DecidableEq r]

variable {O : Matrix t m ℝ} {J : Matrix m r ℝ} {H : Matrix m m ℝ}

private theorem radial_posDef (h : IsGaussianFrame O J) (hH : H.PosDef) : (Jᵀ * H * J).PosDef := by
  have hinj : Function.Injective J.mulVec := by
    intro v w hvw
    have := congrArg (Jᵀ).mulVec hvw
    simpa [Matrix.mulVec_mulVec, h.col] using this
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hinj

private theorem tangent_mul (h : IsGaussianFrame O J) (hH : H.PosDef) :
    (O * H⁻¹ * Oᵀ) * (O * H * Oᵀ - O * H * J * (Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ)) = 1 := by
  have hOO : Oᵀ * O = 1 - J * Jᵀ := eq_sub_of_add_eq h.total
  have hHu := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hNu := (Matrix.isUnit_iff_isUnit_det _).mp (radial_posDef h hH).isUnit
  have e (X : Matrix m t ℝ) : (O * H⁻¹ * Oᵀ) * (O * H * X) =
      O * X - O * H⁻¹ * J * (Jᵀ * H * X) := by
    calc (O * H⁻¹ * Oᵀ) * (O * H * X) =
        O * H⁻¹ * (Oᵀ * O) * (H * X) := by simp only [Matrix.mul_assoc]
      _ = O * (H⁻¹ * (H * X)) - O * H⁻¹ * J * (Jᵀ * H * X) := by
          rw [hOO]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hHu]
  have e2 : O * H * J * (Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ) =
      O * H * (J * ((Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ))) := by
    simp only [Matrix.mul_assoc]
  have e3 : Jᵀ * H * (J * ((Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ))) = Jᵀ * H * Oᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hNu]
  rw [Matrix.mul_sub, e2, e, e, e3, h.row, ← Matrix.mul_assoc O J, h.orth, Matrix.zero_mul]
  abel

/-- The inverse of the tangent covariance, with its radial correction. -/
private theorem tangent_inverse (h : IsGaussianFrame O J) (hH : H.PosDef) :
    (O * H⁻¹ * Oᵀ)⁻¹ = O * H * Oᵀ - O * H * J * (Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ) :=
  Matrix.inv_eq_right_inv (tangent_mul h hH)

/-- The determinant of the tangent covariance. -/
private theorem tangent_det (h : IsGaussianFrame O J) (hH : H.PosDef) :
    (O * H⁻¹ * Oᵀ).det = H.det⁻¹ * (Jᵀ * H * J).det := by
  let U : Matrix (t ⊕ r) m ℝ := Matrix.fromRows O Jᵀ
  have hUt : Uᵀ = Matrix.fromCols Oᵀ J := by
    simp only [U, Matrix.transpose_fromRows, Matrix.transpose_transpose]
  have hJO : Jᵀ * Oᵀ = 0 := by rw [← Matrix.transpose_mul, h.orth, Matrix.transpose_zero]
  have h1 : U * Uᵀ = 1 := by
    rw [hUt, Matrix.fromRows_mul_fromCols, h.row, h.col, h.orth, hJO, Matrix.fromBlocks_one]
  have h2 : Uᵀ * U = 1 := by rw [hUt, Matrix.fromCols_mul_fromRows, h.total]
  have h3 : (U * H * Uᵀ).det = H.det := Matrix.det_conj_of_mul_eq_one h1 h2
  have h4 : U * H * Uᵀ =
      Matrix.fromBlocks (O * H * Oᵀ) (O * H * J) (Jᵀ * H * Oᵀ) (Jᵀ * H * J) := by
    rw [hUt, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  have hN := radial_posDef h hH
  have hNu := (Matrix.isUnit_iff_isUnit_det _).mp hN.isUnit
  let _ := Matrix.invertibleOfIsUnitDet _ hNu
  have h5 := congrArg Matrix.det (tangent_mul h hH)
  rw [h4, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] at h3
  rw [Matrix.det_mul, Matrix.det_one] at h5
  have hH0 := hH.det_pos.ne'
  have hN0 := hN.det_pos.ne'
  rw [← h3] at hH0 ⊢
  have hS0 := (mul_ne_zero_iff.mp hH0).2
  field_simp
  linarith [h5]

end Tangent

theorem GaussianTangentInverse.proof : GaussianTangentInverse.Stmt := by
  intro m t r _ _ _ _ _ _ O J H h hH
  exact tangent_inverse h hH

theorem GaussianTangentDet.proof : GaussianTangentDet.Stmt := by
  intro m t r _ _ _ _ _ _ O J H h hH
  exact tangent_det h hH

theorem GaussianStationarySquare.proof : GaussianStationarySquare.Stmt := by
  intro t k _ _ _ B P F μ z hP hm
  dsimp only
  have ht : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hb (a : t → ℝ) (b : k → ℝ) : a ⬝ᵥ (Bᵀ *ᵥ b) = (B *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hs (a b : t → ℝ) : a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  have hg (a : t → ℝ) :
      a ⬝ᵥ ((Bᵀ * B) *ᵥ a) = (B *ᵥ a) ⬝ᵥ (B *ᵥ a) := by
    rw [← mulVec_mulVec, hb]
  simp only [mulVec_sub, sub_mulVec, sub_dotProduct, dotProduct_sub, add_dotProduct,
    dotProduct_add, hg]
  rw [hs μ z]
  simp only [hm, dotProduct_neg, hb]
  rw [dotProduct_comm F (B *ᵥ z), dotProduct_comm F (B *ᵥ μ)]
  ring

theorem GaussianBlockSquare.proof : GaussianBlockSquare.Stmt := by
  intro ι κ _ _ _ _ K Q x y M hM P Knext z d
  let μ := P *ᵥ y
  have hb (a : ι → ℝ) (b : κ → ℝ) : a ⬝ᵥ (Qᵀ *ᵥ b) = (Q *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have ht : Mᵀ = M := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hs (a b : ι → ℝ) : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  have hu := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hm : M *ᵥ μ = Qᵀ *ᵥ y := by
    change M *ᵥ ((M⁻¹ * Qᵀ) *ᵥ y) = _
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hx : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (K *ᵥ x) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    change x ⬝ᵥ ((K + Qᵀ * Q) *ᵥ x) = _
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, hb]
  change x ⬝ᵥ (K *ᵥ x) + (y - Q *ᵥ x) ⬝ᵥ (y - Q *ᵥ x) =
    (x - μ) ⬝ᵥ (M *ᵥ (x - μ)) + y ⬝ᵥ ((1 - Q * P) *ᵥ y)
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, sub_mulVec, one_mulVec]
  rw [hs μ x, hm, hb, hb, hx, ← mulVec_mulVec y Q P, ← show P *ᵥ y = μ from rfl,
    dotProduct_comm y (Q *ᵥ x), dotProduct_comm y (Q *ᵥ μ)]
  ring

theorem GaussianBlockVariance.proof : GaussianBlockVariance.Stmt := by
  intro ι κ _ _ _ _ K Q ell x y M hM C P hK hY
  have hu := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hC : Cᵀ = C := by
    simpa [C, conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  have hPt : Pᵀ = Q * C := by simp [P, transpose_mul, hC]
  let K' := (1 : Matrix κ κ ℝ) - Q * P
  have ht : K'ᵀ = K' := by simp [K', P, transpose_sub, transpose_mul, hC, Matrix.mul_assoc]
  have hM' : M *ᵥ x = ell + Qᵀ *ᵥ (Q *ᵥ x) := by
    simp only [M, add_mulVec, hK, mulVec_mulVec]
  have hx : x = C *ᵥ ell + P *ᵥ (Q *ᵥ x) := by
    have h := congrArg C.mulVec hM'
    simpa only [mulVec_mulVec, mulVec_add, P, show C * M = 1 from nonsing_inv_mul M hu,
      one_mulVec, Matrix.mul_assoc] using h
  have hd : x - P *ᵥ (Q *ᵥ x) = C *ᵥ ell := by
    exact sub_eq_of_eq_add hx
  have hy : K' *ᵥ (Q *ᵥ x) = Pᵀ *ᵥ ell := by
    change (1 - Q * P) *ᵥ (Q *ᵥ x) = _
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_sub, hd, hPt, mulVec_mulVec]
  calc
    ell ⬝ᵥ x = ell ⬝ᵥ (C *ᵥ ell) + (Pᵀ *ᵥ ell) ⬝ᵥ (Q *ᵥ x) := by
      nth_rw 1 [hx]
      rw [dotProduct_add, dotProduct_mulVec ell P, ← mulVec_transpose]
    _ = _ := by
      congr 1
      have hs (a b : κ → ℝ) : a ⬝ᵥ (K' *ᵥ b) = b ⬝ᵥ (K' *ᵥ a) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
      have hKy : K' *ᵥ y = Pᵀ *ᵥ ell := hY
      calc
        (Pᵀ *ᵥ ell) ⬝ᵥ (Q *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (K' *ᵥ y) := by
          rw [hKy, dotProduct_comm]
        _ = y ⬝ᵥ (K' *ᵥ (Q *ᵥ x)) := hs _ _
        _ = _ := by rw [hy, dotProduct_comm]

private theorem det_updateCol_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (o : ι) (s : ℝ) (hrow : ∀ i, ∑ j, K i j = 0) :
    (K + s • (of fun _ _ => 1 : Matrix ι ι ℝ)).det =
      (K.updateCol o (fun _ => s * Fintype.card ι)).det := by
  let A := K + s • (of fun _ _ => 1 : Matrix ι ι ℝ)
  let c : ℝ := Fintype.card ι
  have hc : 0 < c := by
    have : Nonempty ι := ⟨o⟩
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hsum (i : ι) : ∑ j, A i j = s * c := by
    simp [A, Finset.sum_add_distrib, hrow, c, mul_comm]
  let B := A.updateCol o (fun _ => s * c)
  let C := K.updateCol o (fun _ => s * c)
  have hB : B.det = A.det := by
    simpa [B, hsum] using det_updateCol_sum A o (fun _ => (1 : ℝ))
  have hBC : Bᵀ.det = Cᵀ.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (fun i => if i = o then 0 else c⁻¹)
      o (by simp) (fun i j => ?_)
    by_cases hi : i = o
    · subst i
      simp [B, C]
    · simp [B, C, A, hi]
      rw [← mul_assoc, mul_comm c⁻¹ s, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  simpa [det_transpose, hB, A, C] using hBC

theorem GaussianPinnedDet.proof : GaussianPinnedDet.Stmt := by
  intro ι _ _ K o s hK hrow J incl
  have ht : Kᵀ = K := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.eq
  have hcol (j : ι) : ∑ i, K i j = 0 := by
    rw [← hrow j]
    exact Finset.sum_congr rfl fun i _ => (congrFun (congrFun ht i) j).symm
  let c : ℝ := Fintype.card ι
  let B := K.updateCol o (fun _ => s * c)
  let C := B.updateRow o (fun j => if j = o then s * c ^ 2 else 0)
  have hsum (j : ι) : ∑ i, B i j = if j = o then s * c ^ 2 else 0 := by
    by_cases hj : j = o
    · subst j
      simp [B, c, pow_two, mul_left_comm]
    · simp [B, hj, hcol]
  have hC : C.det = B.det := by
    have hfun : (∑ i, (1 : ℝ) • B i) = fun j => if j = o then s * c ^ 2 else 0 := by
      funext j
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply, one_smul] using hsum j
    change (B.updateRow o (fun j => if j = o then s * c ^ 2 else 0)).det = B.det
    rw [← hfun]
    exact (det_updateRow_sum B o (fun _ => (1 : ℝ))).trans (one_smul ℝ B.det)
  let e := Equiv.sumCompl (fun i : ι => i = o)
  let D : Matrix {i : ι // i = o} {i : ι // i = o} ℝ := of fun _ _ => s * c ^ 2
  have hblocks : C.submatrix e e =
      fromBlocks D 0 (of fun _ _ => s * c) (K.submatrix incl incl) := by
    ext (i | i) (j | j)
    · simp [C, D, e, i.property, j.property]
    · simp [C, e, i.property, j.property]
    · simp [C, B, e, updateRow_ne i.property, j.property]
    · simp [C, B, e, incl, updateRow_ne i.property, updateCol_ne j.property]
  let : Unique {i : ι // i = o} :=
    ⟨⟨⟨o, rfl⟩⟩, fun i => Subtype.ext i.property⟩
  have hD : D.det = s * c ^ 2 := det_unique D
  calc
    (K + s • J).det = B.det := det_updateCol_const K o s hrow
    _ = C.det := hC.symm
    _ = (C.submatrix e e).det := (det_submatrix_equiv_self e C).symm
    _ = _ := by rw [hblocks, det_fromBlocks_zero₁₂, hD]

end SigmaModel.Bg
