module

public import YMFlow.M2.Proofs.ChangeVariables.Const
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: `𝒜` is covariant, has a covariant inverse, and `[t²]𝔧(𝒜) = 0` (11:324-331)

Each of the six factors is covariant with a covariant inverse; `𝔧(1 + 𝔫) = 0` for the four nilpotent
factors and `[t²]𝔧 = 0` for the constant `C₂`, `S` (l.covariant (iv)); `𝔧` is additive.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

/-! ## Covariance of the operators -/

theorem cov_chi (h : Facts K W0 X) : M2.IsCov (M2.adInt X K.b) (M2.adCell X 1) (chiMap K.b N) := by
  rw [chiMap_eq]; exact cst_isCov h.iChi

theorem cov_injI (h : Facts K W0 X) : M2.IsCov (M2.adCell X K.b) (M2.adFree X K.b) (injI K.b N) := by
  rw [injI_eq]; exact cst_isCov h.iI

theorem cov_injIstar (h : Facts K W0 X) : M2.IsCov (M2.adFree X K.b) (M2.adCell X K.b) (injIstar K.b N) := by
  rw [injIstar_eq]; exact cst_isCov h.iIt

theorem cov_injInt (h : Facts K W0 X) : M2.IsCov (M2.adFun X K.b) (M2.adInt X K.b) (injInt K.b N) := by
  rw [injInt_eq]; exact cst_isCov h.iJ

theorem cov_grad (X : Lie N) : M2.IsCov (M2.adCell X K.b) (M2.adFun X K.b) (gradTilde K.b X) :=
  YMFlow.Lib.Taylor.isCov_gradTilde _ (Lib.Misc.K_b_pos K) X

theorem cov_Gt (h : Facts K W0 X) : M2.IsCov (M2.adCell X K.b) (M2.adInt X K.b) (Gt K.b X) :=
  isCov_mul (cov_grad X) (cov_injInt h)

theorem cov_Qadj (h : Facts K W0 X) : M2.IsCov (M2.adCell X K.b) (M2.adCell X 1) (qPrime K X).adj :=
  isCov_adj (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adCell_transpose X K.b) h.covQ

theorem cov_Jop (h : Facts K W0 X) : M2.IsCov (M2.adCell X K.b) (M2.adCell X 1) (Jop K W0 X) :=
  isCov_mul (cov_injI h) (isCov_mul h.covC (isCov_mul (cov_injIstar h) (cov_Qadj h)))

theorem cov_negQ (h : Facts K W0 X) : M2.IsCov (M2.adCell X 1) (M2.adCell X K.b) (-(qPrime K X)) := by
  rw [← neg_one_smul ℝ (qPrime K X)]; exact isCov_smul _ h.covQ

/-! ## The factors -/

theorem cov_nA1 (h : Facts K W0 X) : M2.IsCov (M2.adTriple X K.b) (M2.adTriple X K.b) (nA1 K.b N) :=
  isCov_fromRows isCov_zero (isCov_fromRows (isCov_fromCols isCov_zero
    (isCov_fromCols isCov_zero (isCov_smul _ (cov_chi h)))) isCov_zero)

theorem cov_nA2 (h : Facts K W0 X) : M2.IsCov (M2.adTriple X K.b) (M2.adTriple X K.b) (nA2 K.b X) :=
  isCov_fromRows (isCov_fromCols isCov_zero (isCov_fromCols (isCov_mul (cov_injIstar h) (cov_Gt h))
    isCov_zero)) isCov_zero

theorem cov_nA3 (h : Facts K W0 X) : M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (nA3 K W0 X) :=
  isCov_fromRows (isCov_fromCols isCov_zero (isCov_smul _ (cov_Jop h))) isCov_zero

theorem cov_nA5 (h : Facts K W0 X) : M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (nA5 K X) :=
  isCov_fromRows isCov_zero (isCov_fromCols (cov_negQ h) isCov_zero)

theorem cov_F1 (h : Facts K W0 X) :
    M2.IsCov (M2.adTriple X K.b) (M2.adTriple X K.b) (TKernel.one + nA1 K.b N) ∧
      M2.HasCovInv (M2.adTriple X K.b) (M2.adTriple X K.b) (TKernel.one + nA1 K.b N) := by
  refine cov_one_add (cov_nA1 h) ?_
  exact tri_mid_sq _

theorem cov_F2 (h : Facts K W0 X) :
    M2.IsCov (M2.adTriple X K.b) (M2.adTriple X K.b) (TKernel.one + nA2 K.b X) ∧
      M2.HasCovInv (M2.adTriple X K.b) (M2.adTriple X K.b) (TKernel.one + nA2 K.b X) := by
  refine cov_one_add (cov_nA2 h) ?_
  exact tri_upper_sq _

theorem cov_F3 (h : Facts K W0 X) :
    M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (TKernel.one + nA3 K W0 X) ∧
      M2.HasCovInv (M2.adPair X K.b) (M2.adPair X K.b) (TKernel.one + nA3 K W0 X) := by
  haveI := KBK.of_isCov (cov_Jop h)
  refine cov_one_add (cov_nA3 h) ?_
  exact upper_sq _

theorem cov_F5 (h : Facts K W0 X) :
    M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (TKernel.one + nA5 K X) ∧
      M2.HasCovInv (M2.adPair X K.b) (M2.adPair X K.b) (TKernel.one + nA5 K X) := by
  haveI := KBK.of_isCov (cov_negQ h)
  refine cov_one_add (cov_nA5 h) ?_
  exact lower_sq _

theorem intw_C2 (h : Facts K W0 X) : M2.adPair X K.b * MC K.b N = MC K.b N * M2.adTriple X K.b := by
  refine intw_of_isCov_cst ?_
  rw [← cA2_eq]
  exact isCov_fromRows (isCov_fromCols (cov_injI h) (isCov_fromCols (cst_isCov h.iMi) isCov_zero))
    (isCov_fromCols isCov_zero (isCov_fromCols isCov_zero isCov_one))

theorem intw_S (X : Lie N) (b : ℕ) (s : ℝ) : M2.adPair X b * MS b N s = MS b N s * M2.adPair X b := by
  refine intw_of_isCov_cst ?_
  rw [← sA4_eq]
  exact isCov_fromRows (isCov_fromCols isCov_one isCov_zero) (isCov_fromCols isCov_zero (isCov_smul _ isCov_one))

theorem cov_C2 (h : Facts K W0 X) :
    M2.IsCov (M2.adPair X K.b) (M2.adTriple X K.b) (cA2 K.b N) ∧
      M2.HasCovInv (M2.adPair X K.b) (M2.adTriple X K.b) (cA2 K.b N) := by
  rw [cA2_eq]; exact cov_cst (intw_C2 h) (MC_mul_MCi _ _) (MCi_mul_MC _ _)

theorem cov_S (K : Construction N ε) (X : Lie N) :
    M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (sA4 K.b N (K.b : ℝ)⁻¹) ∧
      M2.HasCovInv (M2.adPair X K.b) (M2.adPair X K.b) (sA4 K.b N (K.b : ℝ)⁻¹) := by
  have hb : (K.b : ℝ) ≠ 0 := by exact_mod_cast (Lib.Misc.K_b_pos K).ne'
  rw [sA4_eq]
  exact cov_cst (intw_S X _ _) (MS_mul_MS (inv_mul_cancel₀ hb)) (MS_mul_MS (mul_inv_cancel₀ hb))

end YMFlow.M2.Proofs.ChangeVariables
