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
public import YMFlow.Lib.Misc.Misc09
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M2.Proofs.CovOps.HessK
public import Mathlib.Analysis.Calculus.SmoothSeries
import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.SUChart.PJ2
import YMFlow.Lib.SUChart.PJ3
import YMFlow.Lib.Taylor.Taylor19

/-!
# x.covops, helper: the identities (e.threeids)

The product of two `t`-kernels of Taylor coefficients, the second with finite columns, has the Taylor
coefficients of the finite sums of the products (`mul_taylor`). The fine links are the pairs of a cell and a
link of the cell (`linkE`), so the sums over the cells and the cell coordinates are sums over the links, and
`Q'∇̃ψ = ∇^{(t)}(ψ(b·))`, `𝒦̃∇̃ = 0`, `𝒦∇^{(t)} = 0` follow from `dq_grad` and `hess_grad`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Links and cells -/

/-! ## Products of Taylor coefficients -/

/-! ## `𝒦̃∇̃ = 0` and `𝒦∇^{(t)} = 0` -/

theorem Kcoarse_mul_grad (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) : (Kcoarse W0 X).mul (gradCoarse X) = 0 := by
  obtain ⟨t₀, ht₀, h⟩ := Lib.SUChart.stat_magField K hI
  rw [Lib.SUChart.Kcoarse_eq, Lib.Taylor.gradCoarse_eq]
  exact Lib.SUChart.hess_mul_grad _ 1 one_pos X ((Lib.SUChart.eventually_abs_le ht₀).mono fun t ht => (h X hX c Cj W0 t ht).1)

/-! ## `Q'∇̃ψ = ∇^{(t)}(ψ(b·))` -/

end YMFlow.M2.Proofs.CovOps
