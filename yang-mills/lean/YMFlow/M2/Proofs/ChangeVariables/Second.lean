module

public import YMFlow.M2.Proofs.ChangeVariables.GramA
import YMFlow.Lib.Misc.Misc14

/-!
# l.changevariables: `𝒜⁻¹(∇̃ ⊕ 0)ℬ(χ,φ) = (0, χ, b⁻¹∇^{(t)}φ)` (11:317-321)

The key is `∇̃φ̄ = 𝒥∇^{(t)}φ`: `∇̃φ̄` vanishes on the tree links (`M_𝒯Ē = 0`), so `∇̃φ̄ = II*∇̃φ̄`, and
`(K̃ + Q'*Q')∇̃φ̄ = Q'*∇^{(t)}φ` by (e.threeids) and `(φ̄)(b·) = φ`; hence `I*∇̃φ̄ = 𝒞I*Q'*∇^{(t)}φ`. Then
`𝒜(0, χ, b⁻¹∇φ) = (∇̃ ⊕ 0)ℬ(χ,φ)` using `𝒦∇^{(t)} = 0`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.Resolvent (tkernel_mul_zero tkernel_zero_mul)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

/-- `∇̃φ̄ = II*∇̃φ̄`. -/
theorem E_split (K : Construction N ε) (X : Lie N) :
    (injI K.b N).mul ((injIstar K.b N).mul ((gradTilde K.b X).mul (barExt K.b N))) =
      (gradTilde K.b X).mul (barExt K.b N) := by
  have hP : (cst (P0 K.b N)).mul ((gradTilde K.b X).mul (barExt K.b N)) = 0 := by
    rw [← mul_assoc', P0_mul_gradTilde, barExt_eq, cst_mul_cst, MT_mul_Ebar, cst_zero]
  have hI : (injI K.b N).mul (injIstar K.b N) = TKernel.one - cst (P0 K.b N) := by
    rw [injI_eq, injIstar_eq, cst_mul_cst, ← cst_one, ← cst_sub, ← I0_mul_I0t, add_sub_cancel_right]
  rw [← mul_assoc', hI, sub_mul', one_mul', hP, sub_zero]

/-- **`∇̃φ̄ = 𝒥∇^{(t)}φ`.** -/
theorem E_eq (h : Facts K W0 X) :
    (gradTilde K.b X).mul (barExt K.b N) = (Jop K W0 X).mul (gradCoarse X) := by
  obtain ⟨i1, -, i3, i4, i5, i6, -⟩ := h.kbk
  have hq : (Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).mul ((gradTilde K.b X).mul (barExt K.b N)) =
      (qPrime K X).adj.mul (gradCoarse X) := by
    rw [add_mul', ← mul_assoc', h.three2, tkernel_zero_mul, zero_add, mul_assoc', ← mul_assoc' (qPrime K X), h.three1,
      mul_assoc', restrB_eq, barExt_eq, cst_mul_cst, Rmat_mul_Ebar (Lib.Misc.K_b_pos K), cst_one, mul_one']
  have hc : (M2.CinvOp K W0 X).mul ((injIstar K.b N).mul ((gradTilde K.b X).mul (barExt K.b N))) =
      (injIstar K.b N).mul ((qPrime K X).adj.mul (gradCoarse X)) := by
    rw [M2.CinvOp, mul_assoc', mul_assoc', E_split, hq]
  have hs : (injIstar K.b N).mul ((gradTilde K.b X).mul (barExt K.b N)) =
      (Cop K W0 X).mul ((injIstar K.b N).mul ((qPrime K X).adj.mul (gradCoarse X))) := by
    rw [← hc, ← mul_assoc' (Cop K W0 X), h.c_cinv, one_mul']
  rw [← E_split, hs, Jop]
  simp only [mul_assoc']

/-- `𝒜(0, χ, b⁻¹∇φ) = (∇̃ ⊕ 0)ℬ(χ,φ)`. -/
theorem AR_eq (h : Facts K W0 X) :
    (changeA K W0 X).mul (TKernel.fromRows (0 : TKernel (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N))
      (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel (IntIdx K.b N) (FunIdx 1 N)))
        (TKernel.fromCols (0 : TKernel (CellIdx 1 N) (IntIdx K.b N)) ((K.b : ℝ)⁻¹ • gradCoarse X)))) =
      (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))).mul (changeB K.b X) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h.kbk
  rw [A_block h]
  simp only [fromRows_mul', fromCols_mul_fromRows', mul_fromCols', tkernel_mul_zero, tkernel_zero_mul, mul_one',
    zero_add, changeB]
  rw [fromCols_fromRows, ← fromCols_add, add_zero, zero_add]
  refine congrArg₂ TKernel.fromRows (congrArg₂ TKernel.fromCols rfl ?_) (congrArg₂ TKernel.fromCols rfl ?_)
  · rw [smul_mul', mul_smul', add_mul', mul_smul', mul_add', E_eq h, smul_smul, ← mul_inv, ← sq, Gt]
    simp only [mul_assoc']
  · rw [smul_mul', mul_smul', h.three3, smul_zero, smul_zero]

/-- **`𝒜⁻¹(∇̃ ⊕ 0)ℬ(χ,φ) = (0, χ, b⁻¹∇^{(t)}φ)`**, for every covariant two-sided inverse of `𝒜`. -/
theorem second (h : Facts K W0 X)
    (Ainv : TKernel (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N)) (CellIdx K.b N ⊕ CellIdx 1 N))
    (hc : M2.IsCov (M2.adTriple X K.b) (M2.adPair X K.b) Ainv) (h2 : Ainv.mul (changeA K W0 X) = TKernel.one) :
    Ainv.mul ((TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))).mul
        (changeB K.b X)) =
      TKernel.fromRows (0 : TKernel (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N))
        (TKernel.fromRows (TKernel.fromCols TKernel.one (0 : TKernel (IntIdx K.b N) (FunIdx 1 N)))
          (TKernel.fromCols (0 : TKernel (CellIdx 1 N) (IntIdx K.b N)) ((K.b : ℝ)⁻¹ • gradCoarse X))) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h.kbk
  haveI := KBK.of_isCov hc
  haveI : KBK (changeA K W0 X) := by rw [A_block h]; infer_instance
  rw [← AR_eq h, ← mul_assoc', h2, one_mul']

end YMFlow.M2.Proofs.ChangeVariables
