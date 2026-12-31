module

public import YMFlow.M2.Proofs.ChangeVariables.Facts
public import YMFlow.M2.Proofs.ChangeVariables.Shapes
public import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: `𝒜` as a product of six factors (11:324-329)

`𝒜 = (1 + 𝔫₅)·S·(1 + 𝔫₃)·C₂·(1 + 𝔫₂)·(1 + 𝔫₁)`:
`(a,χ,B) ↦ (a, χ + b⁻¹χ_B, B)`, `(a,ψ,B) ↦ (a + I*∇̃ψ, ψ, B)`, `C₂(a,ψ,B) = (Ia + M_𝒯ψ, B)` (constant, the gradient
on the tree links), `(A,B) ↦ (A + b⁻¹𝒥B, B)`, `S(A,B) = (A, b⁻¹B)`, `(A,v) ↦ (A, v - Q'A)`. The second map of
the paper is `C₂·(1 + 𝔫₂)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow
open YMFlow.Lib.Resolvent (tkernel_mul_zero tkernel_zero_mul)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Kernel bounds of the operators -/

instance kbk_injI (b N : ℕ) : KBK (injI b N) := by rw [injI_eq]; infer_instance
instance kbk_injIstar (b N : ℕ) : KBK (injIstar b N) := by rw [injIstar_eq]; infer_instance
instance kbk_injInt (b N : ℕ) : KBK (injInt b N) := by rw [injInt_eq]; infer_instance
instance kbk_barExt (b N : ℕ) : KBK (barExt b N) := by rw [barExt_eq]; infer_instance
instance kbk_restrB (b N : ℕ) : KBK (restrB b N) := by rw [restrB_eq]; infer_instance
instance kbk_chiMap (b N : ℕ) : KBK (chiMap b N) := by rw [chiMap_eq]; infer_instance

instance neZero_b (K : Construction N ε) : NeZero K.b := ⟨(Lib.Misc.K_b_pos K).ne'⟩

instance kbk_gradTilde (b : ℕ) [NeZero b] (X : Lie N) : KBK (gradTilde b X) :=
  .of_isCov (YMFlow.Lib.Taylor.isCov_gradTilde b (NeZero.pos b) X)

instance kbk_gradCoarse (X : Lie N) : KBK (gradCoarse X) :=
  ⟨YMFlow.Lib.Misc.kbt_of_cov (YMFlow.Lib.Taylor.gradCoarse_cov X).choose_spec⟩

/-- The kernel bounds given by the facts. -/
theorem Facts.kbk {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (h : Facts K W0 X) :
    KBK (Ktilde K.b W0 X) ∧ KBK (Kcoarse W0 X) ∧ KBK (qPrime K X) ∧ KBK (qPrime K X).adj ∧
      KBK (M2.CinvOp K W0 X) ∧ KBK (Cop K W0 X) ∧ KBK (Cop K W0 X).adj :=
  ⟨.of_isCov h.covKt, .of_isCov h.covK, .of_isCov h.covQ,
    .of_isCov (YMFlow.Lib.Misc.isCov_adj (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adCell_transpose X K.b) h.covQ), .of_isCov h.covCinv,
    .of_isCov h.covC, .of_isCov (YMFlow.Lib.Misc.isCov_adj (Lib.Taylor.adFree_transpose X K.b) (Lib.Taylor.adFree_transpose X K.b) h.covC)⟩

/-! ## The factors -/

/-- `∇̃` on internal functions. -/
@[expose] def Gt (b : ℕ) (X : Lie N) : TKernel (CellIdx b N) (IntIdx b N) := (gradTilde b X).mul (injInt b N)

/-- `𝔫₁`: `B ↦ b⁻¹χ_B` into the internal functions. -/
@[expose] def nA1 (b N : ℕ) :
    TKernel (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) :=
  TKernel.fromRows 0 (TKernel.fromRows (TKernel.fromCols 0 (TKernel.fromCols 0 ((b : ℝ)⁻¹ • chiMap b N))) 0)

/-- `𝔫₂`: `ψ ↦ I*∇̃ψ` into the free fields. -/
@[expose] def nA2 (b : ℕ) (X : Lie N) :
    TKernel (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) :=
  TKernel.fromRows (TKernel.fromCols 0 (TKernel.fromCols ((injIstar b N).mul (Gt b X)) 0)) 0

/-- `C₂(a,ψ,B) = (Ia + M_𝒯ψ, B)`. -/
@[expose] def cA2 (b N : ℕ) : TKernel (CellIdx b N ⊕ CellIdx 1 N) (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) :=
  TKernel.fromRows (TKernel.fromCols (injI b N) (TKernel.fromCols (cst (Mi b N)) 0))
    (TKernel.fromCols 0 (TKernel.fromCols 0 TKernel.one))

/-- `𝔫₃`: `B ↦ b⁻¹𝒥B` into the fine fields. -/
@[expose] def nA3 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  TKernel.fromRows (TKernel.fromCols 0 ((K.b : ℝ)⁻¹ • Jop K W0 X)) 0

/-- `S_s(A, B) = (A, sB)`. -/
@[expose] def sA4 (b N : ℕ) (s : ℝ) : TKernel (CellIdx b N ⊕ CellIdx 1 N) (CellIdx b N ⊕ CellIdx 1 N) :=
  TKernel.fromRows (TKernel.fromCols TKernel.one 0) (TKernel.fromCols 0 (s • TKernel.one))

/-- `𝔫₅`: `A ↦ -Q'A` into the coarse fields. -/
@[expose] def nA5 (K : Construction N ε) (X : Lie N) :
    TKernel (CellIdx K.b N ⊕ CellIdx 1 N) (CellIdx K.b N ⊕ CellIdx 1 N) :=
  TKernel.fromRows 0 (TKernel.fromCols (-(qPrime K X)) 0)

instance kbk_Jop (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) [KBK (Cop K W0 X)]
    [KBK (qPrime K X).adj] : KBK (Jop K W0 X) := by unfold Jop; infer_instance
instance kbk_nA1 (b N : ℕ) : KBK (nA1 b N) := by unfold nA1; infer_instance
instance kbk_Gt (b : ℕ) [NeZero b] (X : Lie N) : KBK (Gt b X) := by unfold Gt; infer_instance

instance kbk_nA2 (b : ℕ) [NeZero b] (X : Lie N) : KBK (nA2 b X) := by unfold nA2; infer_instance
instance kbk_cA2 (b N : ℕ) : KBK (cA2 b N) := by unfold cA2; infer_instance

/-! ## The product -/

/-- `I I*∇̃ + M_𝒯 = ∇̃` on internal functions: the tree rows of `∇̃` are `M_𝒯`. -/
theorem split_grad (K : Construction N ε) (X : Lie N) :
    cst (Mi K.b N) + (injI K.b N).mul ((injIstar K.b N).mul (Gt K.b X)) = Gt K.b X := by
  have hP := P0_mul_gradTilde (b := K.b) (N := N) X
  rw [cst_mul] at hP
  rw [injI_eq, injIstar_eq, cst_mul, cst_mul, Gt, injInt_eq, mul_cst]
  funext n y y'
  have e := congrFun (congrFun (congrFun hP n) y) y'
  have hI : I0 K.b N * (I0 K.b N).transpose = 1 - P0 K.b N := by rw [← I0_mul_I0t]; abel
  simp only [Pi.add_apply]
  rw [← Matrix.mul_assoc, hI, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (P0 K.b N), e,
    ← MT_mul_Jint]
  simp only [cst]
  split_ifs <;> simp

theorem cA2_mul_N2 (K : Construction N ε) (X : Lie N) :
    (cA2 K.b N).mul (TKernel.one + nA2 K.b X) =
      TKernel.fromRows (TKernel.fromCols (injI K.b N) (TKernel.fromCols (Gt K.b X) 0))
        (TKernel.fromCols 0 (TKernel.fromCols 0 TKernel.one)) := by
  rw [cA2, nA2, fromRows_mul', mul_tri_upper, mul_tri_upper, split_grad, tkernel_zero_mul, add_zero]

theorem A_prefix (K : Construction N ε) (X : Lie N) :
    (cA2 K.b N).mul ((TKernel.one + nA2 K.b X).mul (TKernel.one + nA1 K.b N)) =
      TKernel.fromRows (TKernel.fromCols (injI K.b N)
          (TKernel.fromCols (Gt K.b X) ((Gt K.b X).mul ((K.b : ℝ)⁻¹ • chiMap K.b N))))
        (TKernel.fromCols 0 (TKernel.fromCols 0 TKernel.one)) := by
  rw [← mul_assoc', cA2_mul_N2, nA1, fromRows_mul', mul_tri_mid, mul_tri_mid, tkernel_zero_mul, add_zero, zero_add]

/-- **`𝒜` is the product of the six factors.** -/
theorem A_eq {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} (h : Facts K W0 X) :
    changeA K W0 X = (TKernel.one + nA5 K X).mul ((sA4 K.b N (K.b : ℝ)⁻¹).mul
      ((TKernel.one + nA3 K W0 X).mul ((cA2 K.b N).mul
        ((TKernel.one + nA2 K.b X).mul (TKernel.one + nA1 K.b N))))) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h.kbk
  have hG : (Gt K.b X).mul ((K.b : ℝ)⁻¹ • chiMap K.b N) + (K.b : ℝ)⁻¹ • Jop K W0 X =
      (K.b : ℝ)⁻¹ • (Jop K W0 X + (gradTilde K.b X).mul ((injInt K.b N).mul (chiMap K.b N))) := by
    rw [Gt, mul_smul', mul_assoc', smul_add, add_comm]
  rw [A_prefix, nA3, upper_mul, sA4, scale_mul, nA5, lower_mul]
  simp only [changeA, changeAfine, mul_fromCols', tkernel_mul_zero, mul_one', ← fromCols_add, add_zero,
    neg_mul', ← sub_eq_add_neg]
  rw [hG, Gt]

end YMFlow.M2.Proofs.ChangeVariables
