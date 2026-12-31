module

public import YMFlow.M1.Proofs.Normal.WBound2
public import YMFlow.Defs.Measure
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
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.Torus.Torus13

@[expose] public section

noncomputable section

namespace YMFlow.M1.Normal

open YMFlow

variable {N : ℕ}

theorem wilsonAction_one (hN : 2 ≤ N) {L : ℕ+} :
    wilsonAction (1 : Field (Torus L) (SU N)) = 0 := by
  unfold wilsonAction
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : hol (1 : Field (Torus L) (SU N)) p = 1 := by simp [hol]
  rw [h]
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  simp [rho, hN']

theorem secondDerivBounds_canon {c : ℝ} {Cj : ℕ → ℝ} {C : ℝ} (hN : 2 ≤ N)
    (W : LocalTerms N c Cj) (hW : W.a = canonicalWilsonTerm) (hc : c ≤ 1) (hC : 1 ≤ C) :
    SecondDerivBounds W C := by
  have hk := Lib.OneStep.kernel_canon hN W hW
  refine ⟨fun A => ?_, fun k => ?_⟩
  · rw [hk, curlKern_quad]
    have h0 : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hc0 : 0 < c := W.c_pos
    constructor <;> nlinarith
  · have : W.symbol k = symbolK0 k := by
      rw [LocalTerms.symbol_eq_symbolK, hk]
      ext i i'
      exact Lib.Torus.symbolK_curl_eq k i i'
    rw [this, sub_self]
    have h0 : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by
      unfold mnorm
      exact norm_eq_zero.2 rfl
    rw [h0]
    positivity

end YMFlow.M1.Normal
