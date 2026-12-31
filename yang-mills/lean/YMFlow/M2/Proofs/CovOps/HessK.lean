module
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Taylor.Taylor27

/-!
# x.covops, helper: `𝒦̃` and `𝒦` — covariance, self-adjointness, the values at `t = 0`

`𝒦̃ = tKernelOf b (t ↦ H(exp(t thB_b X)))`, `𝒦 = tKernelOf 1 (t ↦ H(exp(t thB_1 X)))` (`LinField`), covariant by
`hessKernel_cov`; self-adjoint by the symmetry of the second derivative; at `t = 0` the field is flat and the
sum over all `(p, S)` is the sum over `HessIdx` of the Core's `LocalTerms.hessian`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Kcoarse_adj (W0 : LocalAction N c Cj) (X : Lie N) : (Kcoarse W0 X).adj = Kcoarse W0 X := by
  rw [Lib.SUChart.Kcoarse_eq]
  exact Lib.SUChart.tKernelOf_adj 1 W0.toLocalTerms _

/-! ## `t = 0` -/

theorem linF_zero (θ : Link ℤ → ℝ) (X : Lie N) : Lib.Taylor.linF_CovOps θ X 0 = 1 := by
  funext e
  simp only [Lib.Taylor.linF_CovOps, zero_mul, zero_smul, Lib.SUChart.expSU_zero']
  rfl

theorem rv_single (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (X' : Lie N)
    (h : ((e.1 - p, e.2) : Link ℤ) ∈ S) :
    Lib.Taylor.rv_CovOps S p e X' = Pi.single (⟨(e.1 - p, e.2), h⟩ : S) X' := by
  funext l
  simp only [Lib.Taylor.rv_CovOps, Pi.single_apply]
  have : ((l.1.1 + p, l.1.2) : Link ℤ) = e ↔ l = ⟨(e.1 - p, e.2), h⟩ := by
    constructor
    · intro hl
      subst hl
      apply Subtype.ext
      simp
    · intro hl
      subst hl
      simp
  by_cases h' : ((l.1.1 + p, l.1.2) : Link ℤ) = e
  · rw [if_pos h', if_pos (this.1 h')]
  · rw [if_neg h', if_neg (fun h'' => h' (this.2 h''))]

theorem actionHess_one (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) :
    actionHess W 1 e e' X' Y' = W.hessian e e' X' Y' := by
  rw [Lib.Taylor.actionHess_eq, LocalTerms.hessian]
  have hsupp : Function.support (fun q => Lib.Taylor.hterm_CovOps W 1 e e' X' Y' q) ⊆
      {q | ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2} := by
    intro q hq
    by_contra h
    simp only [Set.mem_setOf_eq, not_and_or] at h
    exact hq (Lib.Taylor.hterm_zero W 1 e e' X' Y' q h)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun t => ?_
  rw [Lib.Taylor.hterm_chart_CovOps, hessTerm, derivX, rv_single _ _ _ _ t.2.1, rv_single _ _ _ _ t.2.2]
  rfl

theorem hessKernel_zero (b : ℕ) (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (Kinf : Kern)
    (hK : ∀ e e' X Y, W.hessian e e' X Y = Kinf e e' * inner ℝ X Y) (y y' : Pt ℤ) (a a' : CellIdx b N) :
    (tKernelOf b fun t => actionHess W (Lib.Taylor.linF_CovOps θ X t)) 0 y y' a a' =
      if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0 := by
  show taylorCoeff 0 _ = _
  rw [Lib.Taylor.taylorCoeff_zero_eq]
  simp only
  rw [linF_zero, actionHess_one, hK, orthonormal_iff_ite.mp (lieBasis N).orthonormal]
  split_ifs <;> simp

theorem Ktilde_zero (b : ℕ) (W0 : LocalAction N c Cj) (X : Lie N) (Kinf : Kern)
    (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y) (y y' : Pt ℤ) (a a' : CellIdx b N) :
    Ktilde b W0 X 0 y y' a a' = if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0 := by
  rw [Lib.SUChart.Ktilde_eq]
  exact hessKernel_zero b W0.toLocalTerms _ X Kinf hK y y' a a'

theorem Kcoarse_zero (W0 : LocalAction N c Cj) (X : Lie N) (Kinf : Kern)
    (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y) (y y' : Pt ℤ) (a a' : CellIdx 1 N) :
    Kcoarse W0 X 0 y y' a a' = if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0 := by
  rw [Lib.SUChart.Kcoarse_eq]
  exact hessKernel_zero 1 W0.toLocalTerms _ X Kinf hK y y' a a'

end YMFlow.M2.Proofs.CovOps
