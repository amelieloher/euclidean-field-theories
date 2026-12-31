module

public import YMFlow.M2.Proofs.ChangeVariables.Kb
public import YMFlow.Lib.Resolvent.XM1

/-!
# l.changevariables: products with the elementary factors

The factors of the proof (11:324-331) are `1 + 𝔫` with one off-diagonal block `𝔫`, and block-diagonal
scalings; their products with blocks, `𝔫² = 0`, and the inverse `1 - 𝔫`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow
open YMFlow.Lib.Resolvent (tkernel_mul_zero tkernel_zero_mul)

variable {ι ι' ι'' κ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq ι'']

/-- `(1 + 𝔫)(1 - 𝔫) = 1` and `(1 - 𝔫)(1 + 𝔫) = 1` when `𝔫² = 0`. -/
theorem one_add_inv {n : TKernel ι ι} [KBK n] (h : n.mul n = 0) :
    (TKernel.one + n).mul (TKernel.one - n) = TKernel.one ∧
      (TKernel.one - n).mul (TKernel.one + n) = TKernel.one := by
  constructor
  · rw [add_mul', one_mul', mul_sub', mul_one', h]; abel
  · rw [sub_mul', one_mul', mul_add', mul_one', h]; abel

/-- The lower factor `(A, B) ↦ (A, B + ZA)`. -/
theorem lower_mul (Z : TKernel ι' ι) (A : TKernel ι κ) (B : TKernel ι' κ) [KBK Z] [KBK A] [KBK B] :
    (TKernel.one + TKernel.fromRows 0 (TKernel.fromCols Z 0)).mul (TKernel.fromRows A B) =
      TKernel.fromRows A (B + Z.mul A) := by
  rw [add_mul', one_mul', fromRows_mul', tkernel_zero_mul, fromCols_mul_fromRows', tkernel_zero_mul, add_zero,
    ← fromRows_add, add_zero]

/-- The upper factor `(A, B) ↦ (A + ZB, B)`. -/
theorem upper_mul (Z : TKernel ι ι') (A : TKernel ι κ) (B : TKernel ι' κ) [KBK Z] [KBK A] [KBK B] :
    (TKernel.one + TKernel.fromRows (TKernel.fromCols 0 Z) 0).mul (TKernel.fromRows A B) =
      TKernel.fromRows (A + Z.mul B) B := by
  rw [add_mul', one_mul', fromRows_mul', tkernel_zero_mul, fromCols_mul_fromRows', tkernel_zero_mul, zero_add,
    ← fromRows_add, add_zero]

/-- The scaling `(A, B) ↦ (A, sB)`. -/
theorem scale_mul (s : ℝ) (A : TKernel ι κ) (B : TKernel ι' κ) [KBK A] [KBK B] :
    (TKernel.fromRows (TKernel.fromCols TKernel.one 0) (TKernel.fromCols 0 (s • TKernel.one))).mul
      (TKernel.fromRows A B) = TKernel.fromRows A (s • B) := by
  rw [fromRows_mul', fromCols_mul_fromRows', fromCols_mul_fromRows', one_mul', tkernel_zero_mul, tkernel_zero_mul,
    smul_mul', one_mul', add_zero, zero_add]

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι''] in
theorem lower_sq (Z : TKernel ι' ι) [KBK Z] :
    (TKernel.fromRows (0 : TKernel ι (ι ⊕ ι')) (TKernel.fromCols Z (0 : TKernel ι' ι'))).mul
      (TKernel.fromRows (0 : TKernel ι (ι ⊕ ι')) (TKernel.fromCols Z (0 : TKernel ι' ι'))) = 0 := by
  rw [fromRows_mul', tkernel_zero_mul, fromCols_mul_fromRows', tkernel_mul_zero, tkernel_zero_mul, add_zero, fromRows_zero]

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι''] in
theorem upper_sq (Z : TKernel ι ι') [KBK Z] :
    (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι ι) Z) (0 : TKernel ι' (ι ⊕ ι'))).mul
      (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι ι) Z) (0 : TKernel ι' (ι ⊕ ι'))) = 0 := by
  rw [fromRows_mul', tkernel_zero_mul, fromCols_mul_fromRows', tkernel_mul_zero, tkernel_zero_mul, add_zero, fromRows_zero]

/-! ## Factors on triples `ι ⊕ (ι' ⊕ ι'')` -/

/-- `(a, ψ, B) ↦ (a + Zψ, ψ, B)`, from the right. -/
theorem mul_tri_upper (Z : TKernel ι ι') (Ya : TKernel κ ι) (Yb : TKernel κ ι') (Yc : TKernel κ ι'')
    [KBK Z] [KBK Ya] [KBK Yb] [KBK Yc] :
    (TKernel.fromCols Ya (TKernel.fromCols Yb Yc)).mul
        (TKernel.one + TKernel.fromRows (TKernel.fromCols 0 (TKernel.fromCols Z 0)) 0) =
      TKernel.fromCols Ya (TKernel.fromCols (Yb + Ya.mul Z) Yc) := by
  rw [mul_add', mul_one', fromCols_mul_fromRows', tkernel_mul_zero, add_zero, mul_fromCols', mul_fromCols', tkernel_mul_zero,
    tkernel_mul_zero, ← fromCols_add, ← fromCols_add, add_zero, add_zero]

/-- `(a, χ, B) ↦ (a, χ + ZB, B)`, from the right. -/
theorem mul_tri_mid (Z : TKernel ι' ι'') (Ya : TKernel κ ι) (Yb : TKernel κ ι') (Yc : TKernel κ ι'')
    [KBK Z] [KBK Ya] [KBK Yb] [KBK Yc] :
    (TKernel.fromCols Ya (TKernel.fromCols Yb Yc)).mul
        (TKernel.one + TKernel.fromRows 0 (TKernel.fromRows (TKernel.fromCols 0 (TKernel.fromCols 0 Z)) 0)) =
      TKernel.fromCols Ya (TKernel.fromCols Yb (Yc + Yb.mul Z)) := by
  rw [mul_add', mul_one', fromCols_mul_fromRows', tkernel_mul_zero, zero_add, fromCols_mul_fromRows', tkernel_mul_zero,
    add_zero, mul_fromCols', mul_fromCols', tkernel_mul_zero, tkernel_mul_zero, ← fromCols_add, ← fromCols_add, add_zero,
    add_zero]

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι''] in
theorem tri_upper_sq (Z : TKernel ι ι') [KBK Z] :
    (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι ι) (TKernel.fromCols Z (0 : TKernel ι ι'')))
        (0 : TKernel (ι' ⊕ ι'') (ι ⊕ (ι' ⊕ ι'')))).mul
      (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι ι) (TKernel.fromCols Z (0 : TKernel ι ι'')))
        (0 : TKernel (ι' ⊕ ι'') (ι ⊕ (ι' ⊕ ι'')))) = 0 := by
  simp only [fromRows_mul', fromCols_mul_fromRows', tkernel_mul_zero, tkernel_zero_mul, add_zero, fromRows_zero]

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι''] in
theorem tri_mid_sq (Z : TKernel ι' ι'') [KBK Z] :
    (TKernel.fromRows (0 : TKernel ι (ι ⊕ (ι' ⊕ ι'')))
        (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι' ι) (TKernel.fromCols (0 : TKernel ι' ι') Z))
          (0 : TKernel ι'' (ι ⊕ (ι' ⊕ ι''))))).mul
      (TKernel.fromRows (0 : TKernel ι (ι ⊕ (ι' ⊕ ι'')))
        (TKernel.fromRows (TKernel.fromCols (0 : TKernel ι' ι) (TKernel.fromCols (0 : TKernel ι' ι') Z))
          (0 : TKernel ι'' (ι ⊕ (ι' ⊕ ι''))))) = 0 := by
  simp only [fromRows_mul', fromCols_mul_fromRows', tkernel_mul_zero, tkernel_zero_mul, add_zero, fromRows_zero]

end YMFlow.M2.Proofs.ChangeVariables
