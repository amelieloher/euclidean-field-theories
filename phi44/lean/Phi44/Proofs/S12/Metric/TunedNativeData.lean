module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Proofs.S12.Metric.CommonSize
import Phi44.Proofs.S7b.Shift.LinkPrep

/-!
# Native energies of the tuned chain

The tuned window gives admissibility and the reference parameters on
the forward level. Reading them on the native side of a step gives
the mixture and the centered potential needed for the conditional
profiles. The same enlarged size can be used along the chain.
-/

open Filter MeasureTheory Matrix Real

namespace Phi44.Proofs

/-- At every nonterminal level of the terminal schedule the mass is
at most `θ/b²`. -/
public theorem metric_sched_small {b M j : ℕ} [NeZero b] {θ : ℝ} (hθ : 0 < θ) (hj : j < M) :
    schedAt b M θ j ≤ θ / (b : ℝ) ^ 2 := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (NeZero.pos b)
  have he : (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ (b : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hb (by omega)
  calc
    _ ≤ θ * (b : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left he hθ.le
    _ = _ := by rw [_root_.zpow_neg, zpow_ofNat]; ring

end Phi44.Proofs
