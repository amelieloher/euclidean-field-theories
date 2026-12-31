module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Taylor.Taylor27

/-!
# x.blocksymbols: the coefficients of `t⁰` do not depend on `X`

At `t = 0` the fields `U^{(0)} = Ũ^{(0)}` are flat whatever `X` is, so the coefficients of `t⁰` of the primitive
`t`-kernels `𝒦̃`, `𝒦`, `Q'`, `∇̃`, `∇^{(t)}` do not depend on `X`. The coefficient of `t⁰` of a product, an adjoint, a
sum, an inverse (`TKernel.inv`) and of the calculus (`TKernel.holoC`, whose contour is fixed by the symbol at `t = 0`)
depends only on the coefficients of `t⁰` of the arguments. Hence so do the coefficients of `t⁰` of every `t`-kernel of
the path (11:350-356): `𝒜_ϑ`, `ℬ_ϑ`, `𝒦_ϑ`, `∇_ϑ`, `𝒪`, `𝒪'`, `𝒳`, `𝒵` (11:387, "at `t = 0`"; 11:8).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section Generic

variable {ι ι' ι'' κ κ' : Type}

theorem mul0 [Fintype ι'] {O P : TKernel ι ι'} {O' P' : TKernel ι' ι''} (h : O 0 = P 0) (h' : O' 0 = P' 0) :
    (O.mul O') 0 = (P.mul P') 0 := by
  funext y y''
  simp [TKernel.mul, Fin.sum_univ_three, h, h']

theorem adj0 {O P : TKernel ι ι'} (h : O 0 = P 0) : O.adj 0 = P.adj 0 := by
  funext y y'; simp [TKernel.adj, h]

theorem add0 {O P O' P' : TKernel ι ι'} (h : O 0 = P 0) (h' : O' 0 = P' 0) : (O + O') 0 = (P + P') 0 := by
  simp [h, h']

theorem sub0 {O P O' P' : TKernel ι ι'} (h : O 0 = P 0) (h' : O' 0 = P' 0) : (O - O') 0 = (P - P') 0 := by
  simp [h, h']

theorem smul0 (r : ℝ) {O P : TKernel ι ι'} (h : O 0 = P 0) : (r • O) 0 = (r • P) 0 := by
  simp [h]

theorem fromRows0 {O P : TKernel ι κ} {O' P' : TKernel ι' κ} (h : O 0 = P 0) (h' : O' 0 = P' 0) :
    (TKernel.fromRows O O') 0 = (TKernel.fromRows P P') 0 := by
  funext y y'; simp [TKernel.fromRows, h, h']

theorem fromCols0 {O P : TKernel ι κ} {O' P' : TKernel ι κ'} (h : O 0 = P 0) (h' : O' 0 = P' 0) :
    (TKernel.fromCols O O') 0 = (TKernel.fromCols P P') 0 := by
  funext y y'; simp [TKernel.fromCols, h, h']

theorem tkSum0 {O P : TKernel ι ι'} {O' P' : TKernel κ κ'} (h : O 0 = P 0) (h' : O' 0 = P' 0) :
    (tkSum O O') 0 = (tkSum P P') 0 := by
  funext y y'; simp [tkSum, h, h']

theorem toC0 {O P : TKernel ι ι'} (h : O 0 = P 0) : O.toC 0 = P.toC 0 := by
  show (O 0).toC = (P 0).toC
  rw [h]

theorem inv0 [Fintype ι] [DecidableEq ι] {O P : TKernel ι ι} (h : O 0 = P 0) :
    (TKernel.inv O) 0 = (TKernel.inv P) 0 := by
  have hC := toC0 h
  funext y y'
  simp only [TKernel.inv, TKernelC.re, TKernelC.inv, Matrix.cons_val_zero, hC]

end Generic

/-! ## The primitive `t`-kernels -/

theorem magField0 (X X' : Lie N) : magField X 0 = magField X' 0 := by
  funext e; simp [magField]

theorem magTilde0 (b : ℕ) (X X' : Lie N) : magTilde b X 0 = magTilde b X' 0 := by
  simp only [magTilde, zero_div, magField0 X X']

theorem Ktilde0 (b : ℕ) (W0 : LocalAction N c Cj) (X X' : Lie N) :
    Ktilde b W0 X 0 = Ktilde b W0 X' 0 := by
  funext y y' a a'
  simp only [Ktilde, tKernelOf, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq, magTilde0 b X X']

theorem qPrime0 (K : Construction N ε) (X X' : Lie N) : qPrime K X 0 = qPrime K X' 0 := by
  funext y y' a a'
  simp only [qPrime, tKernelGen, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq, magTilde0 K.b X X',
    magField0 X X']

theorem gradTilde0 (b : ℕ) (X X' : Lie N) : gradTilde b X 0 = gradTilde b X' 0 := by
  funext y y' a a'
  simp only [gradTilde, gradT, tKernelGen, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq,
    magTilde0 b X X']

theorem gradCoarse0 (X X' : Lie N) : gradCoarse X 0 = gradCoarse (N := N) X' 0 := by
  funext y y' a a'
  simp only [gradCoarse, gradT, tKernelGen, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq,
    magField0 X X']

/-! ## The derived `t`-kernels -/

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X X' : Lie N)

theorem CinvOp0 : CinvOp K W0 X 0 = CinvOp K W0 X' 0 :=
  mul0 rfl (mul0 (add0 (Ktilde0 K.b W0 X X') (mul0 (adj0 (qPrime0 K X X')) (qPrime0 K X X'))) rfl)

theorem Cop0 : Cop K W0 X 0 = Cop K W0 X' 0 :=
  inv0 (CinvOp0 K W0 X X')

theorem Jop0 : Jop K W0 X 0 = Jop K W0 X' 0 :=
  mul0 rfl (mul0 (Cop0 K W0 X X') (mul0 rfl (adj0 (qPrime0 K X X'))))

theorem changeAfine0 : changeAfine K W0 X 0 = changeAfine K W0 X' 0 :=
  fromCols0 rfl (fromCols0 (mul0 (gradTilde0 K.b X X') rfl)
    (smul0 _ (add0 (Jop0 K W0 X X') (mul0 (gradTilde0 K.b X X') rfl))))

theorem changeA0 : changeA K W0 X 0 = changeA K W0 X' 0 :=
  fromRows0 (changeAfine0 K W0 X X') (sub0 rfl (mul0 (qPrime0 K X X') (changeAfine0 K W0 X X')))

theorem changeB0 (b : ℕ) : changeB b X 0 = changeB (N := N) b X' 0 :=
  fromCols0 rfl (smul0 _ (add0 rfl (mul0 rfl (mul0 rfl (gradCoarse0 X X')))))

theorem AAstar0 : AAstar K W0 X 0 = AAstar K W0 X' 0 :=
  mul0 (changeA0 K W0 X X') (adj0 (changeA0 K W0 X X'))

theorem BBstar0 (b : ℕ) : BBstar b X 0 = BBstar (N := N) b X' 0 :=
  mul0 (changeB0 X X' b) (adj0 (changeB0 X X' b))

end YMFlow.M2.Proofs.BlockSymbols
