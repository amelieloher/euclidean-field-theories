module
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.Taylor.Taylor32
import YMFlow.Lib.Taylor.Taylor36
import YMFlow.Lib.Torus.Torus11

@[expose] public section

noncomputable section

namespace YMFlow.M1.Normal

open YMFlow

variable {N : ℕ}

/-- The data for the normalized family of any family of local terms with the torus sum of the data. -/
theorem normal_generic {c C : ℝ} {Cj Cj0 : ℕ → ℝ} {L : ℕ+} {α : ℝ}
    {H : Field (Torus L) (SU N) → ℝ} (d0 : AdmissibleData N c C Cj L α H)
    (W₀ : LocalTerms N c Cj0) (hT : ∀ U : Field (Torus L) (SU N), torusSum W₀.a U = d0.W.onTorus U)
    (hsd : SecondDerivBounds W₀ C) (h0 : ∀ k, curlKern.symbolK k = symbolK0 k) (Cj' : ℕ → ℝ)
    (h : ∀ j, 2 * Real.exp c * Cj0 j ≤ Cj' j) :
    ∃ d : AdmissibleData N c C Cj' L α H,
      d.W.a = normalizeFamily W₀.a ∧ d.E = d0.E ∧ d.τ = d0.τ ∧
      (∀ U : Field (Torus L) (SU N), d0.W.onTorus U - d0.W.onTorus (1 : Field (Torus L) (SU N)) =
        torusSum (normalizeFamily W₀.a) U) ∧
      d.W.kernel = Kern.pointAvg W₀.kernel ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm (normalizeFamily W₀.a) 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y) ∧
      (∀ Y, normalizeFamily W₀.a Y 1 = 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (normalizeFamily W₀.a) j es) ∧
        (coverForm (normalizeFamily W₀.a) j hj).TransInv ∧
        (coverForm (normalizeFamily W₀.a) j hj).SymInv) := by
  have hsym : SymInv (torusSum W₀.a (L := L)) := by
    have : (torusSum W₀.a (L := L)) = d0.W.onTorus := funext hT
    rw [this]
    exact d0.W_inv.2
  have hW : ∀ U : Field (Torus L) (SU N),
      (Lib.OneStep.widenLT (Lib.OneStep.normLT W₀) Cj' h).onTorus U = d0.W.onTorus U - d0.W.onTorus (1 : Field (Torus L) (SU N)) :=
    fun U => by
      show torusSum (normalizeFamily W₀.a) U = _
      rw [Lib.Torus.torusSum_normalize W₀ hsym U, hT U, hT 1]
  have hsd' := Lib.Torus.secondDerivBounds_normalize W₀ hsd h0 Cj' h
  refine ⟨Lib.Misc.mkData d0 (Lib.OneStep.widenLT (Lib.OneStep.normLT W₀) Cj' h) hW hsd', rfl, rfl, rfl, fun U => ?_, ?_, ?_,
    Lib.OneStep.normalize_flat W₀, (Lib.OneStep.normal_props W₀).2⟩
  · rw [← hW U]; rfl
  · show (Lib.OneStep.widenLT (Lib.OneStep.normLT W₀) Cj' h).kernel = _
    exact Lib.Taylor.kernel_normalize W₀
  · intro e e' X Y
    show _ = (Lib.OneStep.widenLT (Lib.OneStep.normLT W₀) Cj' h).hessian e e' X Y
    exact (Lib.Taylor.hessian_eq_coverForm (Lib.OneStep.widenLT (Lib.OneStep.normLT W₀) Cj' h) e e' X Y).symm

end YMFlow.M1.Normal
