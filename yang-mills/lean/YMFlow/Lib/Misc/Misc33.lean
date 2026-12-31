module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus09

/-!
# YMFlow.Lib.Misc.Misc33

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.InvG`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Ad(U^{(t)}_f)Υ(x_{ιf},m_{ιf}) = Υ(x_f,m_f)`. -/
theorem Ex_psiL_Upsilon (X : Lie N) (t : ℝ) (f : Link ℤ) :
    YMFlow.Lib.SUChart.Ex X (t * YMFlow.Lib.Laplace.th1 f) * Upsilon X t (ptR (YMFlow.Lib.Torus.flipLink f).1) (midpt (YMFlow.Lib.Torus.flipLink f)) =
      Upsilon X t (ptR f.1) (midpt f) := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex, YMFlow.Lib.SUChart.Upsilon_eq_Ex, ← YMFlow.Lib.SUChart.Ex_add]
  congr 1
  simp only [YMFlow.Lib.Torus.flipLink, ptR, midpt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_sub,
    Int.cast_neg, YMFlow.Lib.Torus.unit_apply', Pi.single_apply, smul_eq_mul, YMFlow.Lib.Laplace.th1]
  by_cases h1 : f.2 = 1
  · simp [h1]
    ring
  · have h1' : (1 : Dir) ≠ f.2 := fun h => h1 h.symm
    simp [h1, h1']

/-- **The inversion pulls the transported field back to the transported field of `A^ι`.** -/
theorem pull_transField (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) :
    YMFlow.Lib.Resolvent.invSym.pull (transField X t A) = transField X t (invA A) := by
  funext f
  rw [YMFlow.Lib.Resolvent.invSym_pull]
  have hm : (magField X t (YMFlow.Lib.Torus.flipLink f))⁻¹ = magField X t f := by
    have := congrFun (YMFlow.Lib.Resolvent.pull_magField X t) f
    rwa [YMFlow.Lib.Resolvent.invSym_pull] at this
  simp only [transField]
  rw [mul_inv_rev, hm, ← YMFlow.Lib.SUChart.expSU_neg, YMFlow.Lib.SUChart.mul_expSU, YMFlow.Lib.Misc.magField_th1 X t f, YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_neg,
    ← YMFlow.Lib.SUChart.matAct_mul, Ex_psiL_Upsilon, ← YMFlow.Lib.Misc.magField_th1]
  rfl

/-- **`W(U^{(t)},A^ι) = W(U^{(t)},A)`** for `A` of finite support. -/
theorem diff_invA (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) {S : Finset (Link ℤ)} {A : Field ℤ (Lie N)}
    (hA : ∀ e ∉ S, A e = 0) :
    W.toLocalTerms.diff (magField X t) (transField X t (invA A)) =
      W.toLocalTerms.diff (magField X t) (transField X t A) := by
  rw [← W.symm YMFlow.Lib.Resolvent.invSym _ _ (finDiff_transField X t hA), YMFlow.Lib.Resolvent.pull_magField, pull_transField]

end YMFlow.Lib.Misc
