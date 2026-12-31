module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergySum

/-!
# Green energy asymptotics

`GreenEnergyAsymptotics.Stmt` combines the absolute summability, the edge
comparison at L2586–L2589, and the logarithm at L2600–L2610.
-/

public section

namespace SigmaModel.Bg

theorem GreenEnergyAsymptotics.proof : GreenEnergyAsymptotics.Stmt := by
  obtain ⟨A, hA, hEdge⟩ := GreenBounds.edge_fourth_power_comparison
  obtain ⟨B, hB, hEnergy⟩ := GreenBounds.energy_sum_asymptotic
  refine ⟨GreenBounds.planeEnergy_square_summable, ?_, A + B, by positivity, ?_⟩
  · simpa only [GreenBounds.planeEdge] using GreenBounds.planeEdge_fourth_summable
  · intro s _ hs
    have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
    have hA' : A / (s : ℝ) ^ 2 ≤ (A + B) / (s : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hB' : B / (s : ℝ) ^ 2 ≤ (A + B) / (s : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine ⟨fun e => ?_, (hEnergy s hs).trans hB'⟩
    simpa only [GreenBounds.planeEdge] using (hEdge s hs e).trans hA'

end SigmaModel.Bg
