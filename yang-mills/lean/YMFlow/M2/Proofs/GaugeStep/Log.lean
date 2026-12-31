module

public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The smooth local logarithm (l.gauge, helper)

Copied from M2 `Orbit/Log.lean` (read-only, not imported; itself from `GaugeDiff/Curve.lean` and M1
`Lowest/LogPath.lean`): `expSU_zero`, `expSU_neg`, `logSU_one`, `matL`, `exists_proj`, `fderiv_log_one`,
`contDiff_exp_mat`, `contDiff_expSU_mat`, `hasDerivAt_expSU_smul`, `continuousAt_absSU`, `absSU_one`.
The facts on `SU(N)` used by l.gauge are collected in `SUF`.
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.GaugeStep

variable {N : ℕ}

/-- The clauses of `Facts.SU.Stmt` used by l.gauge, with `0 < N`. -/
structure SUF (N : ℕ) (c₁ : ℝ) : Prop where
  log : LogRadius N c₁
  pos : 0 < N
  mul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W
  inv : ∀ V : SU N, absSU V⁻¹ = absSU V
  exp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖

end YMFlow.M2.Proofs.GaugeStep
