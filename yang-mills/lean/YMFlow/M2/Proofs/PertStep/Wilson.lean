module

public import YMFlow.Paper.Defs.Perturbative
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
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Taylor.Taylor26

/-!
# x.pertstep, helper: Wilson's action as a local action

The canonical Wilson family of M1 (`canonicalWilsonTerm`, the plaquettes at the origin) has the formal
differences `wilsonDiff` (reindexing the terms `(x, X)` by the plaquettes `(x, ij)`), and these are
invariant under the symmetries of `ℤ⁴`: a symmetry is a point symmetry after a translation
(`sym_pull_eq`, copied from the M2 proof of l.actions, `Actions/Symm.lean`), and for a point symmetry the
holonomy of the pulled field around `p` is conjugate to the holonomy around the image plaquette `pm σ p`
(M1 `Normal/Curl.lean`) or to its inverse.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ}

/-! ## `ρ` -/

/-! ## Translations -/

/-! ## Point symmetries -/

/-! ## The differences of the canonical family -/

/-! ## The Wilson local action and the zero local action -/

theorem canon_one (hN : 2 ≤ N) (X : Finset (Link ℤ)) : canonicalWilsonTerm (N := N) X 1 = 0 := by
  rw [Lib.OneStep.canon_eq]
  refine Finset.sum_eq_zero fun ij _ => ?_
  split_ifs
  · have h : hol (1 : Field ℤ (SU N)) ((0 : Pt ℤ), ij) = 1 := by simp [hol]
    simp only [Lib.OneStep.pf, wilsonCoverTerm, h, Lib.Taylor.rho_one hN]
  · rfl

/-- **Wilson's action as a local action**, with any positive rate. -/
theorem exists_wilsonLA (hN : 2 ≤ N) (c : ℝ) (hc : 0 < c) :
    ∃ (Bj : ℕ → ℝ) (W : LocalAction N c Bj), W.a = canonicalWilsonTerm ∧
      ∀ U V : Field ℤ (SU N), W.diff U V = wilsonDiff U V := by
  obtain ⟨Bj, W, hW⟩ := Lib.OneStep.exists_canonLT (N := N) c hc
  refine ⟨Bj, { W with flat := fun X => by rw [hW]; exact canon_one hN X, symm := ?_ }, hW,
    Lib.OneStep.diff_canon W hW⟩
  intro Θ U V _
  rw [Lib.OneStep.diff_canon W hW, Lib.OneStep.diff_canon W hW, Lib.OneStep.wilsonDiff_sym]

/-- The zero family as local terms, with any rate and constants. -/
def zeroLT' {c : ℝ} (Cj : ℕ → ℝ) (hc : 0 < c) : LocalTerms N c Cj where
  c_pos := hc
  a := fun _ _ => 0
  dep _ _ _ _ := rfl
  smooth _ _ := contDiffAt_const
  gauge _ _ _ := rfl
  summable j := by
    have e : ∀ X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) *
        cNorm (fun _ : Field ℤ (SU N) => (0 : ℝ)) X j = 0 := fun X => by
      rw [Lib.OneStep.cNorm_zero, mul_zero]
    simp only [e, tsum_zero, zero_le]

/-- The zero local action. -/
def zeroLA {c : ℝ} (Cj : ℕ → ℝ) (hc : 0 < c) : LocalAction N c Cj :=
  { zeroLT' Cj hc with
    flat := fun _ => rfl
    symm := fun _ _ _ _ => by simp [LocalTerms.diff, zeroLT'] }

theorem zeroLA_diff {c : ℝ} (Cj : ℕ → ℝ) (hc : 0 < c) (U V : Field ℤ (SU N)) :
    (zeroLA (N := N) Cj hc).diff U V = 0 := by
  simp [LocalTerms.diff, zeroLA, zeroLT']

theorem zeroLA_kernel {c : ℝ} (Cj : ℕ → ℝ) (hc : 0 < c) : (zeroLA (N := N) Cj hc).kernel = 0 := by
  funext e e'
  have h : ∀ X Y : Lie N, (zeroLA (N := N) Cj hc).hessian e e' X Y = 0 := fun X Y => by
    unfold LocalTerms.hessian LocalTerms.hessTerm derivX
    have hc0 : ∀ t : Pt ℤ × Finset (Link ℤ),
        chart ((zeroLA (N := N) Cj hc).a t.2) t.2 1 = fun _ => 0 := fun t => rfl
    simp only [hc0, iteratedFDeriv_fun_zero]
    simp
  simp [LocalTerms.kernel, scalarPart, h]

end YMFlow.M2.Proofs.PertStep
