module

public import SigmaModel.Proofs.JoinCont.NormalizeCollar.PolarIntegral
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.PolarDifferential

/-! # The log-polar energy identity used in `JoinContNormalizeCollar` (C1, P2:L4207–4219) -/

public section

open Set MeasureTheory
open scoped Interval

namespace SigmaModel.JoinContNormalizeCollar

/-- The polar formula for Dirichlet energy uses one continuous spatial derivative. -/
theorem polar_energy_eq {R a b : ℝ} {w : JoinContField}
    (hab : a ≤ b) (hb : Real.exp b < R + 2)
    (hw : ContDiffOn ℝ 1 w (joinContRegion R)) :
    joinContEnergy w (joinContAnnulus (Real.exp a) (Real.exp b)) =
      (∫ u in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖joinRadialDeriv w u θ‖ ^ 2 + ‖joinAngularDeriv w u θ‖ ^ 2) / 2 := by
  have hderiv : ContinuousOn (fderiv ℝ w) (joinContRegion R) :=
    hw.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hD : ContinuousOn (insertionEnergyDensity w) (joinContDisk (Real.exp b)) := by
    apply ContinuousOn.mono _ (Metric.closedBall_subset_ball hb)
    unfold insertionEnergyDensity
    refine ContinuousOn.div_const (continuousOn_finsetSum _ fun i _ => ?_) _
    exact ((hderiv.clm_apply continuousOn_const).norm).pow 2
  rw [joinContEnergy, annulus_integral_log_polar hab hD, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [uIcc_of_le hab] at hu
  have hu' : u ≤ b := hu.2
  have hx : joinPolar u θ ∈ joinContRegion R := by
    rw [joinContRegion, Metric.mem_ball, dist_zero_right, JoinContMean.polar_norm]
    exact (Real.exp_le_exp.mpr hu').trans_lt hb
  have hd := (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  rw [polar_density hd]
  ring

end SigmaModel.JoinContNormalizeCollar
