module

public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor04

/-!
# l.actions, helper: the gauge-transformed link is smooth in the scaling parameter

`z ↦ log(exp(zu) exp(za) exp(zv)⁻¹)` (the link `e` of `gaugeLie (zA) (zφ)`) is `C^∞` at `0` and vanishes
there. M1's `logSU` is `skewPart ∘ logSeries`; `logSeries V` is the sum at `V - 1` of the power series
`Σ_{m ≥ 1} (-1)^{m-1} Y^m / m` (Mathlib `FormalMultilinearSeries.ofScalars`, radius at least `1/2`), so it is
analytic at `1` (the library's `lmat`, `Lib.SUChart.contDiffAt_lmat`), and `skewPart` is real linear. No fact
about `SU(N)` is used.
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.Actions

variable {N : ℕ}

/-! ## The curve -/

set_option backward.isDefEq.respectTransparency false in
/-- **The curve** `z ↦ log(exp(zu) exp(za) exp(zv)⁻¹)` is `C^∞` at `0`. -/
theorem contDiffAt_logSU_gV (u a v : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => logSU (Lib.Taylor.gV u a v z)) 0 := by
  have hg0 : ((Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [Lib.Taylor.gV_zero]
    rfl
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries
      ((Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hg0]
    exact Lib.SUChart.contDiffAt_lmat.congr_of_eventuallyEq Lib.SUChart.eventually_logSeries_eq_lmat
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => logSeries ((Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
    ContDiffAt.comp (g := logSeries) (f := fun z : ℝ => ((Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ))
      (0 : ℝ) h1 (Lib.Gaussian.contDiff_gV_mat u a v).contDiffAt
  exact (Lib.SUChart.skewL_F2_6 N).contDiff.contDiffAt.comp (0 : ℝ) h2

end YMFlow.M2.Proofs.Actions
