module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Set.Finite.List
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import YMFlow.Paper.Defs.S12
public import YMFlow.Lib.Poly.PJ1

/-!
# l.localcoeff: `P(𝒲^s(A_t))` near `(t, s) = 0`

Near `0` the coordinates of `𝒲^s(A_t)` take finitely many values `Om π α (t, s)` (`coord_Wfill_Om`), which
are bounded; so for a polynomial of finite degree with absolutely summable kernels the sums of
`P(𝒲^s(A_t))` converge absolutely, and, grouping the links by their pattern (`HasSum.tsum_fiberwise`),
`P(𝒲^s(A_t))` is a finite sum of products of the `Om`, hence `C^∞` at `0`: `CompWDomain P`
(`compWDomain_of`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Set Filter
open scoped ContDiff Topology

variable {N : ℕ} {d : ℕ} (sl : Fin d → Link ℤ × LieIdx N) (t₀ : Fin d → ℝ)

theorem compWDomain_of (P : ZPoly N) {D : ℕ} (hD : P.DegLE D)
    (hP : ∀ d', Summable fun x : Fin d' → Link ℤ × LieIdx N => |P d' x|) :
    M2.LocalCoeff.CompWDomain P := by
  intro d sl
  have h1 := Lib.Poly.summable_near sl 0 P hP
  have h2 := Lib.Poly.eval_contDiffAt sl 0 P hD hP
  rw [Prod.mk_zero_zero] at h1 h2
  exact ⟨h1, h2⟩

end YMFlow.M2.Proofs.LocalCoeff
