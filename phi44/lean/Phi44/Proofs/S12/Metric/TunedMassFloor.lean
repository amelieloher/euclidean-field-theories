module

public import Phi44.Proofs.S12.Metric.TunedNativeData

/-!
# Bare-mass bound from the tuning band

At paper line 3928 the spin comparison only needs the lower
edge of the bare-mass band. Its center is nonnegative at the
terminal schedule.
-/

open Filter MeasureTheory Matrix Real

namespace Phi44.Proofs

/-- The lower edge of the tuned band is at least minus the band
constant times the bare coupling. -/
public theorem metric_tuned_mass_floor (D : TunedSetup) {g : ℝ} (T : TunedFlow D g)
    (M : ℕ) (hM : 1 ≤ M) (hθ : 0 < D.θ) (hθ' : D.θ ≤ 1) :
    -(D.Cbar * g) ≤ T.lam M := by
  let t := schedAt D.b M D.θ 0
  have ht : 0 ≤ t := by unfold t schedAt; positivity
  have ht' : t ≤ 1 := by
    have hh := metric_sched_small (b := D.b) hθ (show 0 < M by omega)
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    exact hh.trans (div_le_one_of_le₀ (hθ'.trans (one_le_pow₀ hb)) (by positivity))
  have hcenter : 0 ≤ bandCentre t := by
    unfold bandCentre
    exact div_nonneg ht (by linarith only [ht'])
  have hmass := T.isTunedMass M hM
  change IsStopMass D.b D.Q M D.θ g M D.θ D.Cbar D.K' (T.lam M) at hmass
  have htune : |T.lam M - bandCentre t| ≤ D.Cbar * g := hmass.1.1
  linarith only [(abs_le.mp htune).1, hcenter]

end Phi44.Proofs
