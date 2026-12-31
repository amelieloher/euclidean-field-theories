module

public import SigmaModel.Statements.FormCalc.RotLabels

/-! # PinProjections
The rank-one formulas for horizontal and vertical rotations at L4299–L4304.
-/

public section

open scoped Matrix

namespace SigmaModel.FormCalc

open Matrix

private theorem skew_dot_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (e : Fin n → ℝ) : e ⬝ᵥ (A *ᵥ e) = 0 := by
  have h := calc
    e ⬝ᵥ (A *ᵥ e) = (e ᵥ* A) ⬝ᵥ e := dotProduct_mulVec ..
    _ = (A.transpose *ᵥ e) ⬝ᵥ e := by rw [← vecMul_transpose, transpose_transpose]
    _ = -(e ⬝ᵥ (A *ᵥ e)) := by rw [hA, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private theorem rank_two_norm {n : ℕ} (e u : Fin n → ℝ)
    (he : e ⬝ᵥ e = 1) (hu : e ⬝ᵥ u = 0) :
    soNormSq (vecMulVec u e - vecMulVec e u) = u ⬝ᵥ u := by
  have h'u : u ⬝ᵥ e = 0 := (dotProduct_comm ..).trans hu
  simp only [soNormSq, transpose_sub, transpose_vecMulVec, sub_mul, mul_sub,
    vecMulVec_mul_vecMulVec, he, hu, h'u, zero_smul, one_smul, trace_sub,
    trace_vecMulVec, dotProduct_zero, dotProduct_smul]
  ring

private theorem rank_two_split {n : ℕ} (e u : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.transpose = -V) (hVe : V *ᵥ e = 0) :
    let H := vecMulVec u e - vecMulVec e u
    soNormSq (H + V) = soNormSq H + soNormSq V := by
  intro H
  have hVt : V.transpose *ᵥ e = 0 := by rw [hV, neg_mulVec, hVe, neg_zero]
  have hleft : trace (V.transpose * H) = 0 := by
    simp only [H, mul_sub, mul_vecMulVec, trace_sub, trace_vecMulVec, hVt, zero_dotProduct,
      sub_zero]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hVe, zero_dotProduct]
  have hright : trace (H.transpose * V) = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hleft]
  simp only [soNormSq, transpose_add, add_mul, mul_add, trace_add, hleft, hright, add_zero,
    zero_add]
  ring

theorem PinProjections.proof : PinProjections.Stmt := by
  intro n e A hA
  let u : Fin n → ℝ := A *ᵥ (e : Amb n)
  let H := horizontalPart e A
  let V := verticalPart e A
  have he : (e : Amb n) ⬝ᵥ (e : Amb n) = 1 := by
    have h : ‖(e : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
    have hs : ‖(e : Amb n)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hs
    simp only [Real.norm_eq_abs, sq_abs] at hs
    simpa only [pow_two, dotProduct] using hs
  have hu : (e : Amb n) ⬝ᵥ u = 0 := skew_dot_self A hA _
  have h'u : u ⬝ᵥ (e : Amb n) = 0 := (dotProduct_comm ..).trans hu
  have hH : H.transpose = -H := by
    simp [H, horizontalPart, transpose_sub, transpose_vecMulVec, neg_sub]
  have hV : V.transpose = -V := by
    change (A - H).transpose = -(A - H)
    rw [transpose_sub, hA, hH]
    abel
  have hHe : H *ᵥ (e : Amb n) = u := by
    change (vecMulVec u (e : Amb n) - vecMulVec (e : Amb n) u) *ᵥ (e : Amb n) = u
    simp [sub_mulVec, vecMulVec_mulVec, he, h'u]
  have hVe : V *ᵥ (e : Amb n) = 0 := by
    change (A - H) *ᵥ (e : Amb n) = 0
    rw [sub_mulVec, hHe, sub_self]
  have hP : V = (1 - vecMulVec (e : Amb n) (e : Amb n)) * A *
      (1 - vecMulVec (e : Amb n) (e : Amb n)) := by
    have heA : (e : Amb n) ᵥ* A = -u := by
      rw [show (e : Amb n) ᵥ* A = A.transpose *ᵥ (e : Amb n) by
        rw [← vecMul_transpose, transpose_transpose], hA, neg_mulVec]
    change A - (vecMulVec u (e : Amb n) - vecMulVec (e : Amb n) u) = _
    simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul, mul_vecMulVec, heA]
    change _ = A - vecMulVec (e : Amb n) (-u) -
      (vecMulVec u (e : Amb n) - vecMulVec (vecMulVec (e : Amb n) (-u) *ᵥ (e : Amb n))
        (e : Amb n))
    rw [vecMulVec_mulVec, neg_dotProduct, h'u, neg_zero, MulOpposite.op_zero, zero_smul,
      zero_vecMulVec, sub_zero, vecMulVec_neg]
    abel
  refine ⟨hH, hV, ?_, ?_, hP, ?_, ?_, ?_, ?_⟩
  · exact congrArg (WithLp.toLp 2) hHe
  · exact congrArg (WithLp.toLp 2) hVe
  · calc
      soNormSq H = u ⬝ᵥ u := rank_two_norm (e : Amb n) u he hu
      _ = ‖Matrix.toEuclideanLin A (e : Amb n)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simp only [pow_two, dotProduct]
        rfl
  · have hsum : H + V = A := by
      change H + (A - H) = A
      abel
    change soNormSq A = soNormSq H + soNormSq V
    rw [← hsum]
    exact rank_two_split (e : Amb n) u V hV hVe
  · change horizontalPart e H = H
    unfold horizontalPart
    rw [hHe]
    rfl
  · change horizontalPart e V = 0
    simp [horizontalPart, hVe]

end SigmaModel.FormCalc


