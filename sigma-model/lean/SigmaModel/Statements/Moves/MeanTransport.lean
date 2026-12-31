module

public import SigmaModel.Statements.Moves.Transport

/-! u.cpt.triangular-maps (P2:L1710–1714). Smooth transport of observations. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

open scoped ContDiff in
/-- The rotation which carries the observation with its block mean, P2:L1710–1714. It is the
shortest rotation between the two mean directions when both means are longer than 1/2 and the
directions are within 1/4, and smooth and orthogonal everywhere. The noise chord is then kept
exactly, since T maps the old direction to the new one. The transport back is the inverse. -/
def CompactMeanTransport.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ T : Amb n × Amb n → Amb n →L[ℝ] Amb n, ContDiff ℝ ∞ T ∧
    (∀ m m' v, ‖T (m, m') v‖ = ‖v‖) ∧ (∀ m, T (m, m) = ContinuousLinearMap.id ℝ (Amb n)) ∧
    (∀ m m' v, T (m', m) (T (m, m') v) = v) ∧
    (∀ m m' : Amb n, 1 / 2 ≤ ‖m‖ → 1 / 2 ≤ ‖m'‖ → ‖hat m - hat m'‖ ≤ 1 / 4 →
      T (m, m') (hat m) = hat m') ∧
    ∀ (a : Amb n ≃ₗᵢ[ℝ] Amb n) m m' v, T (a m, a m') (a v) = a (T (m, m') v)

end
end SigmaModel
