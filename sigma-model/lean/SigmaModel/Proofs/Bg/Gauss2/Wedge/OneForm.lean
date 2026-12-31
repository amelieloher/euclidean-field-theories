module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OneFormCoefficients

Formalizes L3904 and L4489–L4492.

-/

public section

namespace SigmaModel.Bg

theorem OneFormCoefficients.proof : OneFormCoefficients.Stmt := by
  intro V E _ _ _ _ η dη
  constructor
  · intro q z a b hq hη ψ
    have hq1 : DifferentiableAt ℝ q z := hq.differentiableAt (by norm_num)
    have hq2 : DifferentiableAt ℝ (fderiv ℝ q) z :=
      (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hs : IsSymmSndFDerivAt ℝ q z := hq.isSymmSndFDerivAt (by simp)
    have h : ∀ v w : V, fderiv ℝ (ψ v) z w =
        fderiv ℝ η (q z) (fderiv ℝ q z w) (fderiv ℝ q z v) +
          η (q z) (fderiv ℝ (fderiv ℝ q) z w v) := by
      intro v w
      have h1 : HasFDerivAt (fun y => η (q y)) ((fderiv ℝ η (q z)).comp (fderiv ℝ q z)) z :=
        hη.hasFDerivAt.comp z hq1.hasFDerivAt
      have h2 : HasFDerivAt (fun y => fderiv ℝ q y v)
          ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ q) z)) z :=
        (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hq2.hasFDerivAt
      have := (h1.clm_apply h2).fderiv
      change fderiv ℝ (fun y => η (q y) (fderiv ℝ q y v)) z w = _
      rw [this]
      simp [add_comm]
    rw [h, h, hs a b]; simp only [dη]; ring
  · intro A B x hη
    have h : ∀ M N : E →L[ℝ] E, fderiv ℝ (fun y => η y (M y)) x (N x) =
        fderiv ℝ η x (N x) (M x) + η x (M (N x)) := by
      intro M N
      rw [(hη.hasFDerivAt.clm_apply M.hasFDerivAt).fderiv]
      simp [add_comm]
    rw [h, h]; simp [dη]; ring

end SigmaModel.Bg
