module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Proofs.GaussEquation.Kernel
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Paper.Defs.S9
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.gaussequation, helper: the Gaussian law of the step (PartPSD) and the facts on `Γ^Λ`

`M^Λ` is positive definite (4.9(vi) for `K = D²W_0(1)`, which is in the class, `Kernel.lean`), so `Γ^Λ` and
`covMatT Γ^Λ` are positive semidefinite, `Γ^Λ` is symmetric, `M^Λ Γ^Λ = 1` on the free links, and the Gaussian
field vanishes on the tree almost surely.
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory
open scoped Matrix

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem stepMat_posDef {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (W0 : LocalAction N c Cj) {C : ℝ} (hW : SecondDerivBounds W0.toLocalTerms C) (F : Flow K)
    {m : ℕ} (hm1 : F.Def (m + 1)) :
    (stepMatT K.params (F.side (m + 1)) (F.side m) W0.kernel).PosDef := by
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := kernel_inClass W0.toLocalTerms hW
  obtain ⟨c', C', _, hbody⟩ := hFl η ν hη hη1 hν
  exact ((hbody _ hcl).2.2.2.2.2 (F.side (m + 1)) (F.side m) (F.side_succ hm1)).1

theorem stepMat_mul_gamma {p : BlockParams} {Lc Lf : ℕ+} {Kk : Kern}
    (h : (stepMatT p Lc Lf Kk).PosDef) (e₀ e'' : FreeT p.b Lf) :
    ∑ e' : FreeT p.b Lf, stepMatT p Lc Lf Kk e₀ e' * gammaT p Lc Lf Kk e'.1 e''.1 =
      if e₀ = e'' then 1 else 0 := by
  have hu : IsUnit (stepMatT p Lc Lf Kk).det := isUnit_iff_ne_zero.2 h.det_pos.ne'
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) e₀) e''
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp [gammaT, e'.2, e''.2]

/-- **PartPSD** of x.gaussequation. -/
theorem partPSD {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) :
    _root_.YMFlow.M2.GaussEquation.PartPSD N ε K := fun _ _ W0 _ hW F _ hm1 =>
  ⟨stepMat_posDef hFl W0 hW F hm1, (@Lib.Resolvent.covPSDT_gammaT _ _ _ _ _ (stepMat_posDef hFl W0 hW F hm1))⟩

end YMFlow.M2.Proofs.GaussEquation
