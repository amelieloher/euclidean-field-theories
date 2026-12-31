module

public import SigmaModel.Defs.Stiff.Input

/-!
# `ClockTrajectory`: the two forms of the jets at the pole
P2:L2980, L2993. `poleJet` differentiates the normalized extension of an energy along the graph
chart; `IsDriftEnergyJet` differentiates the energy at `driftChartSpin`. Near the origin the two
functions agree.
-/

public section

open Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.ClockTrajectory

variable {d : ℕ}

private theorem norm_chart {u : Amb d} (hu : ‖u‖ ≤ 1) : ‖driftChart u‖ = 1 := by
  have h : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h2 : ‖driftChart u‖ ^ 2 = 1 := by
    have hn : ∑ j, ‖u j‖ ^ 2 = ‖u‖ ^ 2 := (EuclideanSpace.norm_sq_eq u).symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    change ‖Real.sqrt (1 - ‖u‖ ^ 2)‖ ^ 2 + ∑ j, ‖u j‖ ^ 2 = 1
    rw [hn, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The jets at the pole may be computed with the chart as a map into the spheres. -/
theorem poleJet_eq_chartSpin {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : Config X (d+1) → ℝ) :
    (poleJet U : DriftTensor d X m) =
      driftDerivative (fun u => U (fun x => driftChartSpin (u x))) := by
  have h : (fun u : X → Amb d => normalizedExtension U (fun x => driftChart (u x))) =ᶠ[𝓝 0]
      (fun u => U (fun x => driftChartSpin (u x))) := by
    have hs : ∀ᶠ u : X → Amb d in 𝓝 0, ∀ x, ‖u x‖ < 1 := by
      refine eventually_all.2 fun x => ?_
      have : Tendsto (fun u : X → Amb d => ‖u x‖) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_apply x).norm.tendsto (0 : X → Amb d))
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hs] with u hu
    have h1 : ∀ x, ‖driftChart (u x)‖ = 1 := fun x => norm_chart (hu x).le
    have h0 : ∀ x, driftChart (u x) ≠ 0 := fun x hx => by
      have := h1 x
      rw [hx, norm_zero] at this
      exact zero_ne_one this
    rw [normalizedExtension, dite_eq_left h0]
    congr 1
    funext x
    apply Subtype.ext
    rw [driftChartSpin, dite_eq_left (h1 x)]
    change ‖driftChart (u x)‖⁻¹ • driftChart (u x) = driftChart (u x)
    rw [h1 x, inv_one, one_smul]
  funext I w
  exact congrArg (fun F => F (fun i => Pi.single (I i) (w i)))
    (h.iteratedFDeriv ℝ m).eq_of_nhds

end SigmaModel.ClockTrajectory
