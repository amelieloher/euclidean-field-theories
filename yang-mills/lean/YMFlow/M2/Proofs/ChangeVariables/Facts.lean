module

public import YMFlow.M2.Proofs.ChangeVariables.Kb
public import YMFlow.M2.Proofs.ChangeVariables.Ops
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor05

/-!
# l.changevariables: the facts used, and the intertwinings of the constant matrices

`Facts K W0 X` collects what x.covops, l.covariant (iii) and l.fixedfield (ii) give at `W0 = W_{∞,0}` and
`X` (the proof builds it from the hypotheses). The constant matrices commute with `ad_X` (`intw_of_isCov_cst`);
for `P0`, `MT`, `Mi` and `Lmat` this is derived from the others.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The facts used by the proof, at `W0` and `X`. -/
structure Facts (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : Prop where
  covKt : M2.IsCov (M2.adCell X K.b) (M2.adCell X K.b) (Ktilde K.b W0 X)
  covK : M2.IsCov (M2.adCell X 1) (M2.adCell X 1) (Kcoarse W0 X)
  covQ : M2.IsCov (M2.adCell X 1) (M2.adCell X K.b) (qPrime K X)
  covCinv : M2.IsCov (M2.adFree X K.b) (M2.adFree X K.b) (M2.CinvOp K W0 X)
  covC : M2.IsCov (M2.adFree X K.b) (M2.adFree X K.b) (Cop K W0 X)
  cinv_c : (M2.CinvOp K W0 X).mul (Cop K W0 X) = TKernel.one
  c_cinv : (Cop K W0 X).mul (M2.CinvOp K W0 X) = TKernel.one
  iI : M2.adCell X K.b * I0 K.b N = I0 K.b N * M2.adFree X K.b
  iIt : M2.adFree X K.b * (I0 K.b N).transpose = (I0 K.b N).transpose * M2.adCell X K.b
  iJ : M2.adFun X K.b * Jint K.b N = Jint K.b N * M2.adInt X K.b
  iE : M2.adFun X K.b * Ebar K.b N = Ebar K.b N * M2.adFun X 1
  iR : M2.adFun X 1 * Rmat K.b N = Rmat K.b N * M2.adFun X K.b
  iChi : M2.adInt X K.b * Chi K.b N = Chi K.b N * M2.adCell X 1
  adjKt : (Ktilde K.b W0 X).adj = Ktilde K.b W0 X
  adjK : (Kcoarse W0 X).adj = Kcoarse W0 X
  adjCinv : (M2.CinvOp K W0 X).adj = M2.CinvOp K W0 X
  three1 : (qPrime K X).mul (gradTilde K.b X) = (gradCoarse X).mul (restrB K.b N)
  three2 : (Ktilde K.b W0 X).mul (gradTilde K.b X) = 0
  three3 : (Kcoarse W0 X).mul (gradCoarse X) = 0
  fixed : TKernel.one - (qPrime K X).mul (Jop K W0 X) = Kcoarse W0 X

/-- A constant covariant `t`-kernel commutes with `ad_X`. -/
theorem intw_of_isCov_cst {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ}
    {adE' : Matrix ι' ι' ℝ} {M : Matrix ι ι' ℝ} (h : M2.IsCov adE adE' (cst M)) : adE * M = M * adE' := by
  obtain ⟨Oz, h1, -, h3⟩ := h
  have e := h3 0 0 0
  have e1 := h1 0 0
  simp only [cst, add_zero, and_self, if_true] at e
  simp [covCoeff, Fin.sum_univ_three] at e
  rw [e]
  simpa [adOp, sub_eq_zero] using e1

theorem anti_pair (X : Lie N) (b : ℕ) : (M2.adPair X b).transpose = -M2.adPair X b :=
  YMFlow.Lib.Misc.adS_anti (Lib.Taylor.adCell_transpose X b) (Lib.Taylor.adCell_transpose X 1)
theorem anti_funPair (X : Lie N) (b : ℕ) : (M2.adFunPair X b).transpose = -M2.adFunPair X b :=
  YMFlow.Lib.Misc.adS_anti (Lib.Taylor.adInt_transpose X b) (Lib.Taylor.adFun_transpose X 1)

namespace Facts

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

theorem iP0 (h : Facts K W0 X) : M2.adCell X K.b * P0 K.b N = P0 K.b N * M2.adCell X K.b := by
  have e : P0 K.b N = 1 - I0 K.b N * (I0 K.b N).transpose := by rw [← I0_mul_I0t]; abel
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, h.iI,
    Matrix.mul_assoc, h.iIt, ← Matrix.mul_assoc]

theorem iMT (h : Facts K W0 X) : M2.adCell X K.b * MT K.b N = MT K.b N * M2.adFun X K.b := by
  refine intw_of_isCov_cst ?_
  rw [← P0_mul_gradTilde X]
  exact isCov_mul (cst_isCov h.iP0) (YMFlow.Lib.Taylor.isCov_gradTilde _ (Lib.Misc.K_b_pos K) X)

theorem iMi (h : Facts K W0 X) : M2.adCell X K.b * Mi K.b N = Mi K.b N * M2.adInt X K.b := by
  rw [← MT_mul_Jint, ← Matrix.mul_assoc, h.iMT, Matrix.mul_assoc, h.iJ, Matrix.mul_assoc]

end Facts

end YMFlow.M2.Proofs.ChangeVariables
