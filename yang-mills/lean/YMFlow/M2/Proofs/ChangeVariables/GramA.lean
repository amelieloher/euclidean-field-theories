module

public import YMFlow.M2.Proofs.ChangeVariables.Gram
public import YMFlow.M2.Proofs.ChangeVariables.Core

/-!
# l.changevariables: the block form of `𝒜` (11:328-330)

`𝒜 = [[I, ∇̃, b⁻¹(𝒥 + ∇̃χ)], [-Q'I, 0, b⁻¹K]]` on `(a, χ, B)`, using `Q'∇̃ = ∇·(restriction)` and that the
restriction of an internal function vanishes, and `K = 1 - Q'𝒥` (l.fixedfield (ii)).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.Resolvent (tkernel_mul_zero tkernel_zero_mul)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

theorem adj_zero' {ι ι' : Type} : (0 : TKernel ι ι').adj = 0 := by
  funext n y y'; simp [TKernel.adj]

theorem adj_neg' {ι ι' : Type} (A : TKernel ι ι') : (-A).adj = -A.adj := by
  funext n y y'; simp [TKernel.adj]

theorem adj_injI (b N : ℕ) : (injI b N).adj = injIstar b N := by
  rw [injI_eq, injIstar_eq, cst_adj]

theorem adj_injIstar (b N : ℕ) : (injIstar b N).adj = injI b N := by
  rw [injI_eq, injIstar_eq, cst_adj, Matrix.transpose_transpose]

theorem kbk_adj_of {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {A : TKernel ι ι'} (hE : adE.transpose = -adE) (hE' : adE'.transpose = -adE') (h : M2.IsCov adE adE' A) :
    KBK A.adj :=
  .of_isCov (isCov_adj hE hE' h)

theorem Kt_G (h : Facts K W0 X) : (Ktilde K.b W0 X).mul (Gt K.b X) = 0 := by
  obtain ⟨i1, -⟩ := h.kbk
  rw [Gt, ← mul_assoc', h.three2, tkernel_zero_mul]

theorem Q_G (h : Facts K W0 X) : (qPrime K X).mul (Gt K.b X) = 0 := by
  obtain ⟨-, -, i3, -⟩ := h.kbk
  rw [Gt, ← mul_assoc', h.three1, mul_assoc', restrB_eq, injInt_eq, cst_mul_cst, Rmat_mul_Jint, cst_zero,
    tkernel_mul_zero]

theorem Ga_Kt (h : Facts K W0 X) : (Gt K.b X).adj.mul (Ktilde K.b W0 X) = 0 := by
  have e := congrArg TKernel.adj (Kt_G h)
  rwa [YMFlow.Lib.SUChart.adj_mul, h.adjKt, adj_zero'] at e

theorem C_adj (h : Facts K W0 X) : (Cop K W0 X).adj = Cop K W0 X := by
  obtain ⟨-, -, -, -, i5, i6, i7⟩ := h.kbk
  exact adj_inv h.adjCinv h.cinv_c

theorem J_adj (h : Facts K W0 X) :
    (Jop K W0 X).adj = (qPrime K X).mul ((injI K.b N).mul ((Cop K W0 X).mul (injIstar K.b N))) := by
  obtain ⟨-, -, i3, i4, -, i6, i7⟩ := h.kbk
  simp only [Jop, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj, adj_injI, adj_injIstar, C_adj h,
    mul_assoc']

/-- **The block form of `𝒜`.** -/
theorem A_block (h : Facts K W0 X) :
    changeA K W0 X = TKernel.fromRows
      (TKernel.fromCols (injI K.b N) (TKernel.fromCols (Gt K.b X)
        ((K.b : ℝ)⁻¹ • (Jop K W0 X + (Gt K.b X).mul (chiMap K.b N)))))
      (TKernel.fromCols (-(qPrime K X).mul (injI K.b N))
        (TKernel.fromCols 0 ((K.b : ℝ)⁻¹ • Kcoarse W0 X))) := by
  obtain ⟨-, -, i3, i4, -, i6, i7⟩ := h.kbk
  have e : (gradTilde K.b X).mul ((injInt K.b N).mul (chiMap K.b N)) = (Gt K.b X).mul (chiMap K.b N) := by
    rw [Gt, mul_assoc']
  have g : (gradTilde K.b X).mul (injInt K.b N) = Gt K.b X := rfl
  simp only [changeA, changeAfine, e, g]
  congr 1
  rw [mul_fromCols', mul_fromCols', ← fromCols_smul, ← fromCols_smul, ← fromCols_sub, ← fromCols_sub, Q_G h,
    smul_zero, smul_zero, zero_sub, sub_zero, mul_smul', mul_add', ← mul_assoc', Q_G h, tkernel_zero_mul, add_zero,
    ← smul_sub, h.fixed]

end YMFlow.M2.Proofs.ChangeVariables
