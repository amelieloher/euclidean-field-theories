module

public import YMFlow.M1.Proofs.Normal.WFinal
public import YMFlow.M1.Proofs.Normal.WGeneric
public import YMFlow.M1.Proofs.Normal.WEval
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus13

@[expose] public section

noncomputable section

namespace YMFlow.M1.Normal

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem const_bounds (K : Construction N ε) : K.c ≤ 1 ∧ 1 ≤ K.C := by
  obtain ⟨d, -, -⟩ := K.wilson 1 3 le_rfl
  refine le_one_le d.W.kernel (Lib.Resolvent.kernel_transInv d.W) (Lib.Torus.kernel_row_summable d.W) K.c K.C K.C
    d.W_second.1 fun k => ?_
  rw [← LocalTerms.symbol_eq_symbolK]
  exact d.W_second.2 k

/-- The case `m + 1`. -/
theorem case_succ (K : Construction N ε) (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (Cj' : ℕ → ℝ) (h : ∀ j, 2 * Real.exp K.c * K.Cj j ≤ Cj' j) (h0 : ∀ k, curlKern.symbolK k = symbolK0 k) :
    ∃ d : AdmissibleData N K.c K.C Cj' (F.side (m + 1)) (F.βs (m + 1)) (F.energyAt (m + 1) hm),
      d.W.a = F.Wterm (m + 1) hm ∧ d.E = (F.adm (m + 1) hm).E ∧ d.τ = (F.adm (m + 1) hm).τ ∧
      (∀ U, F.Wt (m + 1) hm U = torusSum (F.Wterm (m + 1) hm) U) ∧
      F.Kt (m + 1) hm = d.W.kernel ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm (F.Wterm (m + 1) hm) 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y) ∧
      (∀ Y, F.Wterm (m + 1) hm Y 1 = 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (F.Wterm (m + 1) hm) j es) ∧
        (coverForm (F.Wterm (m + 1) hm) j hj).TransInv ∧
        (coverForm (F.Wterm (m + 1) hm) j hj).SymInv) := by
  obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := normal_generic (F.data m hm) (F.data m hm).W
    (fun U => rfl) (F.data m hm).W_second h0 Cj' h
  exact ⟨d, h1, h2, h3, h4, h5.symm, h6, h7, h8⟩

/-- The case `m = 0`. -/
theorem case_zero (K : Construction N ε) (F : Flow K) (hm : F.Def 0)
    (Bj : ℕ → ℝ) (CW : LocalTerms N K.c Bj) (hCW : CW.a = canonicalWilsonTerm)
    (Cj' : ℕ → ℝ) (h : ∀ j, 2 * Real.exp K.c * Bj j ≤ Cj' j) :
    ∃ d : AdmissibleData N K.c K.C Cj' (F.side 0) (F.βs 0) (F.energyAt 0 hm),
      d.W.a = F.Wterm 0 hm ∧ d.E = (F.adm 0 hm).E ∧ d.τ = (F.adm 0 hm).τ ∧
      (∀ U, F.Wt 0 hm U = torusSum (F.Wterm 0 hm) U) ∧
      F.Kt 0 hm = d.W.kernel ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm (F.Wterm 0 hm) 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y) ∧
      (∀ Y, F.Wterm 0 hm Y 1 = 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (F.Wterm 0 hm) j es) ∧
        (coverForm (F.Wterm 0 hm) j hj).TransInv ∧ (coverForm (F.Wterm 0 hm) j hj).SymInv) ∧
      ((∀ X, d.E X = 0) ∧
        (∀ U : Field (Torus (F.side 0)) (SU N), torusSum (F.Wterm 0 hm) U = wilsonAction U) ∧
        ∀ A : Link ℤ →₀ Lie N, (coverForm (F.Wterm 0 hm) 2 one_le_two).evalFin ![A, A] =
          ∑ p ∈ plaqAround A.support, ‖curl (⇑A) p‖ ^ 2) := by
  have hN := K.two_le_N
  have hb := const_bounds K
  have hk := Lib.OneStep.kernel_canon hN CW hCW
  have h0 : ∀ k, curlKern.symbolK k = symbolK0 k := fun k => by
    ext i i'; exact Lib.Torus.symbolK_curl_eq k i i'
  have hT : ∀ U : Field (Torus (F.side 0)) (SU N), torusSum CW.a U = (F.adm 0 hm).W.onTorus U := by
    intro U
    rw [hCW, Lib.OneStep.torusSum_canon]
    exact (F.data0_W U).symm
  obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := normal_generic (F.adm 0 hm) CW hT
    (secondDerivBounds_canon hN CW hCW hb.1 hb.2) h0 Cj' h
  have hW : F.Wterm 0 hm = normalizeFamily CW.a := by
    rw [hCW]; rfl
  have hts : ∀ U : Field (Torus (F.side 0)) (SU N), torusSum (F.Wterm 0 hm) U = wilsonAction U := by
    intro U
    rw [hW, ← h4 U]
    show F.data0.W.onTorus U - F.data0.W.onTorus 1 = _
    rw [F.data0_W, F.data0_W, wilsonAction_one hN, sub_zero]
  refine ⟨d, ?_, h2, h3, fun U => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hW]
  · rw [hW]; exact h4 U
  · show curlKern = _
    rw [h5, hk, Kern.pointAvg_eq _ Lib.Resolvent.curlKern_symInv]
  · rw [hW]; exact h6
  · rw [hW]; exact h7
  · rw [hW]; exact h8
  · refine ⟨fun X => ?_, hts, fun A => ?_⟩
    · rw [h2]; exact F.data0_E X
    · rw [hW]
      exact evalFin_canon CW hCW A

end YMFlow.M1.Normal
