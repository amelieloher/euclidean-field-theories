module

public import SigmaModel.Statements.Prob.Adaptive

/-!
# Adaptive failure: `ProbAdaptiveFailure`

P2:L5945–5948, L6095–6097. Integrate the one-step failure bound on
the failure event and iterate the resulting geometric estimate. Proof
adapted from an earlier proof.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbAdaptiveFailure.proof : ProbAdaptiveFailure.Stmt := by
  classical
  intro S _ T _ μ F p hF _ hμ1 hμ hT j
  induction j with
  | zero => simpa using (prob_le_one (μ := μ 0) (s := F))
  | succ j ih =>
    rw [hμ, Measure.bind_apply hF (T j).measurable.aemeasurable]
    calc
      (∫⁻ s, T j s F ∂μ j) ≤ ∫⁻ s, F.indicator (fun _ => 1 - p) s ∂μ j :=
        lintegral_mono fun s => (hT j s).trans (by
          by_cases hs : s ∈ F <;> simp [hs])
      _ = (1 - p) * μ j F := lintegral_indicator_const hF _
      _ ≤ (1 - p) * (1 - p) ^ j := by gcongr
      _ = _ := by rw [pow_succ, mul_comm]

end SigmaModel
