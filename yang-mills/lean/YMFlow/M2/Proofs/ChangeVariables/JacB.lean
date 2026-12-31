module

public import YMFlow.M2.Proofs.ChangeVariables.FactorB
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: `ℬ` is covariant, has a covariant inverse, and `[t²]𝔧(ℬ) = 0` (11:331)
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.Resolvent (tkernel_mul_zero)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

/-- `C_B(χ,φ) = χ + b⁻²φ̄`. -/
@[expose] def Cb (b N : ℕ) : TKernel (FunIdx b N) (IntIdx b N ⊕ FunIdx 1 N) :=
  TKernel.fromCols (injInt b N) (((b : ℝ) ^ 2)⁻¹ • barExt b N)

/-- `𝔫_B(χ,φ) = (b⁻²χ_{∇φ}, 0)`. -/
@[expose] def nB (b : ℕ) (X : Lie N) : TKernel (IntIdx b N ⊕ FunIdx 1 N) (IntIdx b N ⊕ FunIdx 1 N) :=
  TKernel.fromRows (TKernel.fromCols 0 (((b : ℝ) ^ 2)⁻¹ • (chiMap b N).mul (gradCoarse X))) 0

instance kbk_Cb (b N : ℕ) : KBK (Cb b N) := by unfold Cb; infer_instance
instance kbk_nB (b : ℕ) (X : Lie N) : KBK (nB b X) := by unfold nB; infer_instance

theorem Cb_eq (b N : ℕ) : Cb b N = cst (MB b N) := by
  funext n y y'
  by_cases hn : n = 0 ∧ y = y' <;>
    ext i (j | j) <;> simp [Cb, MB, injInt_eq, barExt_eq, cst, TKernel.fromCols, hn]

theorem B_eq (b : ℕ) (X : Lie N) : changeB b X = (Cb b N).mul (TKernel.one + nB b X) := by
  rw [mul_add', mul_one', Cb, nB, fromCols_mul_fromRows', mul_fromCols', tkernel_mul_zero, tkernel_mul_zero, add_zero,
    ← fromCols_add, add_zero, mul_smul', changeB, smul_add]

theorem cov_gradCoarse (X : Lie N) : M2.IsCov (M2.adCell X 1) (M2.adFun X 1) (gradCoarse X) :=
  ⟨_, (YMFlow.Lib.Taylor.gradCoarse_cov X).choose_spec⟩

theorem cov_nB (h : Facts K W0 X) : M2.IsCov (M2.adFunPair X K.b) (M2.adFunPair X K.b) (nB K.b X) :=
  isCov_fromRows (isCov_fromCols isCov_zero (isCov_smul _ (isCov_mul (cov_chi h) (cov_gradCoarse X)))) isCov_zero

theorem cov_FB (h : Facts K W0 X) :
    M2.IsCov (M2.adFunPair X K.b) (M2.adFunPair X K.b) (TKernel.one + nB K.b X) ∧
      M2.HasCovInv (M2.adFunPair X K.b) (M2.adFunPair X K.b) (TKernel.one + nB K.b X) := by
  refine cov_one_add (cov_nB h) ?_
  exact upper_sq _

theorem intw_Cb (h : Facts K W0 X) : M2.adFun X K.b * MB K.b N = MB K.b N * M2.adFunPair X K.b := by
  refine intw_of_isCov_cst ?_
  rw [← Cb_eq]
  exact isCov_fromCols (cst_isCov h.iJ |> fun e => by rw [injInt_eq]; exact e)
    (isCov_smul _ (by rw [barExt_eq]; exact cst_isCov h.iE))

theorem cov_Cb (h : Facts K W0 X) :
    M2.IsCov (M2.adFun X K.b) (M2.adFunPair X K.b) (Cb K.b N) ∧
      M2.HasCovInv (M2.adFun X K.b) (M2.adFunPair X K.b) (Cb K.b N) := by
  rw [Cb_eq]
  exact cov_cst (intw_Cb h) (MB_mul_MBi (Lib.Misc.K_b_pos K) N) (MBi_mul_MB (Lib.Misc.K_b_pos K) N)

theorem jfrak_FB (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (TKernel.one + nB K.b X) 2 = 0 := by
  refine jfrak_nil hC (anti_funPair X K.b) (Sum.elim (fun _ => True) fun _ => False) (cov_nB h) ?_
  intro n y y' i j hij
  rcases i with i | i <;> rcases j with j | j <;> simp_all [nB, TKernel.fromRows, TKernel.fromCols]

theorem jfrak_Cb (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (Cb K.b N) 2 = 0 := by
  have hi := (cov_Cb h).2
  rw [Cb_eq] at hi ⊢
  exact jfrak_cst hC (Lib.Taylor.adFun_transpose X K.b) (anti_funPair X K.b) (intw_Cb h) hi

/-- **`ℬ` is covariant, has a covariant inverse, and `[t²]𝔧(ℬ) = 0`.** -/
theorem changeB_props (hC : M2.Covariant.Stmt) (h : Facts K W0 X) :
    M2.IsCov (M2.adFun X K.b) (M2.adFunPair X K.b) (changeB K.b X) ∧
      M2.HasCovInv (M2.adFun X K.b) (M2.adFunPair X K.b) (changeB K.b X) ∧ jfrak (changeB K.b X) 2 = 0 := by
  have c := cov_mul (cov_Cb h) (cov_FB h)
  rw [B_eq]
  exact ⟨c.1, c.2, jfrak_mul hC (Lib.Taylor.adFun_transpose X K.b) (anti_funPair X K.b) (anti_funPair X K.b) (cov_Cb h) (cov_FB h)
    (jfrak_Cb hC h) (jfrak_FB hC h)⟩

end YMFlow.M2.Proofs.ChangeVariables
