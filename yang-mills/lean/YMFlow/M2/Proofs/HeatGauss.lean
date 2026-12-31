module

public import YMFlow.M2.Proofs.HeatGauss.PartG
public import YMFlow.M2.Proofs.HeatGauss.PartDom
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Paper.Defs.S9
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Torus.Torus07

/-!
# x.heatgauss: the heat semigroup on a torus is a Gaussian expectation, and the recursion computes `P_j`

`PartT`, `PartTGen`: `T_t` and the Gaussian expectation agree on polynomials
(`heat_gaussExpT`). `PartP`: the cumulant sum is `[s^j] -log μ(s)` and `-log` of the heat flow of `exp(-Σ s^j Y_j)`
solves the recursion (`partP`). `PartG`: mixed derivatives of `P_j` (`partG`). `PartDom`: `partDom`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

theorem partT {N : ℕ} {ε : ℝ} (K : Construction N ε) (hFl : Fluctuation.Stmt N ε K) : HeatGauss.PartT K := by
  intro Kq Lc Lf hK hL P D t hP ht X
  have hM := Lib.Resolvent.stepMatT_posDef K hFl hK hL
  exact Lib.Torus.heat_gaussExpT Subtype.val (gammaT K.params Lc Lf Kq) (Lib.Resolvent.covPSDT_gammaT K.params Lc Lf Kq hM)
    (Lib.Resolvent.gammaT_symm K.params Lc Lf Kq hM) P D t hP ht X

theorem partTGen (N : ℕ) : HeatGauss.PartTGen N := by
  intro Lc Lf Γ hΓ hsym P D t hP ht X
  exact Lib.Torus.heat_gaussExpT id Γ hΓ hsym P D t hP ht X

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.HeatRec.Stmt N) →
    (_root_.YMFlow.M2.Vertices.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    _root_.YMFlow.M2.HeatGauss.Stmt N ε K :=
  fun N _ K hHR hV hFl => ⟨partP K hHR hV hFl, partG K hHR hV hFl, partT K hFl, partTGen N, partDom K hV hFl⟩

end YMFlow.M2.Proofs.HeatGauss
