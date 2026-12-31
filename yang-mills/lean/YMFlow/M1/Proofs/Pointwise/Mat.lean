module

public import YMFlow.Defs.Group
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Proofs.Pointwise.Calc
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ}

/-- The derivatives of `Y ↦ ρ(exp(Y) W)` are bounded on the unit ball, uniformly in `W ∈ SU(N)`. -/
theorem exists_bound_rrM (n : ℕ) :
    ∃ B : ℝ, ∀ (W : SU N) (X : Lie N), ‖X‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (W : Lib.SUChart.Mat N)) X‖ ≤ B := by
  have h1 : Continuous fun p : Lie N × Lib.SUChart.Mat N =>
      iteratedFDeriv ℝ n (fun q : Lie N × Lib.SUChart.Mat N => Lib.SUChart.rrM N q.2 q.1) p :=
    Lib.SUChart.contDiff_rrM.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hc : Continuous fun p : Lie N × Lib.SUChart.Mat N => ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N p.2) p.1‖ := by
    have h2 : ∀ p : Lie N × Lib.SUChart.Mat N, iteratedFDeriv ℝ n (Lib.SUChart.rrM N p.2) p.1 =
        (iteratedFDeriv ℝ n (fun q : Lie N × Lib.SUChart.Mat N => Lib.SUChart.rrM N q.2 q.1) p).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Lie N) (Lib.SUChart.Mat N)) := fun p =>
      Lib.Taylor.iteratedFDeriv_fst_slice Lib.SUChart.contDiff_rrM n p.1 p.2
    simp_rw [h2]
    exact continuous_norm.comp ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ (Lie N) (Lib.SUChart.Mat N))).continuous.comp h1)
  have hK : IsCompact (Metric.closedBall (0 : Lie N) 1 ×ˢ
      Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))) :=
    (isCompact_closedBall _ _).prod (isCompact_range continuous_subtype_val)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun W X hX => ?_⟩
  have := hB (X, (W : Lib.SUChart.Mat N)) ⟨by simpa using hX, W, rfl⟩
  simpa using this

end YMFlow.M1.Pointwise
