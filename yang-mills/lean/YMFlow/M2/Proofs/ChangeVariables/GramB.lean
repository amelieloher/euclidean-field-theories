module

public import YMFlow.M2.Proofs.ChangeVariables.GramA
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: (e.blockform) `𝒜*(K̃ ⊕ 1)𝒜 = 𝒞⁻¹ ⊕ 0 ⊕ b⁻²K` (11:316, 11:328-330)

The nine entries `a_i K̃ u_j + b_i v_j` of the Gram form of the block form of `𝒜`: `K̃∇̃ = 0` kills the
middle row and column, and the corners are the identities of `Core`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.Resolvent (tkernel_mul_zero tkernel_zero_mul)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

theorem Kt_Gx (h : Facts K W0 X) {ρ : Type} (Y : TKernel (IntIdx K.b N) ρ) [KBK Y] :
    (Ktilde K.b W0 X).mul ((Gt K.b X).mul Y) = 0 := by
  obtain ⟨i1, -⟩ := h.kbk
  rw [← mul_assoc', Kt_G h, tkernel_zero_mul]

theorem Ga_Ktx (h : Facts K W0 X) {ρ : Type} [Fintype ρ] (Y : TKernel (CellIdx K.b N) ρ) [KBK Y]
    [KBK (Gt K.b X).adj] : (Gt K.b X).adj.mul ((Ktilde K.b W0 X).mul Y) = 0 := by
  obtain ⟨i1, -⟩ := h.kbk
  rw [← mul_assoc', Ga_Kt h, tkernel_zero_mul]

theorem isCov_neg' {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {A : TKernel ι ι'} (h : M2.IsCov adE adE' A) : M2.IsCov adE adE' (-A) := by
  rw [← neg_one_smul ℝ A]; exact isCov_smul _ h

theorem target_eq {ι κ1 κ2 : Type} (A : TKernel ι ι) (Z : TKernel κ2 κ2) :
    M2.tkSum A (M2.tkSum (0 : TKernel κ1 κ1) Z) =
      TKernel.fromRows (TKernel.fromCols A (TKernel.fromCols 0 0))
        (TKernel.fromRows (TKernel.fromCols 0 (TKernel.fromCols 0 0)) (TKernel.fromCols 0 (TKernel.fromCols 0 Z))) := by
  funext n y y'; ext (i | i | i) (j | j | j) <;> simp [M2.tkSum, TKernel.fromRows, TKernel.fromCols]

theorem blockform (h : Facts K W0 X) :
    (changeA K W0 X).adj.mul ((M2.tkSum (Ktilde K.b W0 X) TKernel.one).mul (changeA K W0 X)) =
      M2.tkSum (M2.CinvOp K W0 X)
        (M2.tkSum (0 : TKernel (IntIdx K.b N) (IntIdx K.b N)) (((K.b : ℝ) ^ 2)⁻¹ • Kcoarse W0 X)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h.kbk
  have aC := Lib.Taylor.adCell_transpose X K.b
  have aC1 := Lib.Taylor.adCell_transpose X 1
  haveI := kbk_adj_of aC (Lib.Taylor.adInt_transpose X K.b) (cov_Gt h)
  haveI := kbk_adj_of (Lib.Taylor.adInt_transpose X K.b) aC1 (cov_chi h)
  haveI := kbk_adj_of aC aC1 (cov_Jop h)
  haveI := kbk_adj_of aC (Lib.Taylor.adFree_transpose X K.b) (cov_injI h)
  haveI := kbk_adj_of aC aC1 (isCov_smul (K.b : ℝ)⁻¹ (isCov_add (cov_Jop h) (isCov_mul (cov_Gt h) (cov_chi h))))
  haveI := kbk_adj_of aC1 (Lib.Taylor.adFree_transpose X K.b) (isCov_mul h.covQ (cov_injI h))
  haveI := kbk_adj_of aC1 (Lib.Taylor.adFree_transpose X K.b) (isCov_neg' (isCov_mul h.covQ (cov_injI h)))
  haveI := kbk_adj_of aC1 aC1 (isCov_smul (K.b : ℝ)⁻¹ h.covK)
  haveI := kbk_adj_of aC1 (Lib.Taylor.adInt_transpose X K.b) (isCov_zero (ι := CellIdx 1 N) (κ := IntIdx K.b N))
  rw [A_block h]
  simp only [adj_fromRows, adj_fromCols]
  rw [gram3, target_eq]
  simp only [adj_neg', YMFlow.Lib.SUChart.adj_mul, adj_smul, YMFlow.Lib.SUChart.adj_add, adj_injI, adj_zero', J_adj h, h.adjK,
    mul_smul', smul_mul', mul_add', add_mul', neg_mul', mul_neg', mul_assoc', Kt_Gx h, Ga_Ktx h, Kt_G h,
    tkernel_mul_zero, tkernel_zero_mul, smul_zero, add_zero, neg_zero]
  have hCi : M2.CinvOp K W0 X = (injIstar K.b N).mul
      ((Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).mul (injI K.b N)) := rfl
  have hJ : Jop K W0 X = (injI K.b N).mul ((Cop K W0 X).mul ((injIstar K.b N).mul (qPrime K X).adj)) := rfl
  have c13 := core13 hCi h.cinv_c hJ h.fixed.symm
  have c31 := core31 hCi h.c_cinv hJ h.fixed.symm
  have c33 := core33 hCi h.cinv_c hJ h.fixed.symm
  simp only [mul_assoc'] at c31 c33
  refine congrArg₂ TKernel.fromRows (congrArg₂ TKernel.fromCols ?_ (congrArg₂ TKernel.fromCols rfl ?_))
    (congrArg₂ TKernel.fromRows rfl (congrArg₂ TKernel.fromCols ?_ (congrArg₂ TKernel.fromCols rfl ?_)))
  · rw [neg_neg, hCi, add_mul', mul_add']; simp only [mul_assoc']
  · rw [← smul_add, ← sub_eq_add_neg, c13, smul_zero]
  · rw [← smul_neg, ← smul_add, ← sub_eq_add_neg, c31, smul_zero]
  · rw [← smul_add, ← smul_add, c33, smul_smul, ← mul_inv, ← sq]

end YMFlow.M2.Proofs.ChangeVariables
