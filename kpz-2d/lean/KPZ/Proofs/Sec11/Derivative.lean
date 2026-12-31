module

import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Common.Growth
public import KPZ.Statements.Sec11.Derivative
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec10.Boxes
public import KPZ.Statements.Sec10.Stationary
import KPZ.Proofs.Sec11.Derivative.CostConvergence
import KPZ.Proofs.Sec11.Derivative.Joint
import KPZ.Proofs.Sec11.Derivative.Mass
import KPZ.Proofs.Sec11.Derivative.Scales
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Proposition 11.18: the derivative at strong coupling -/

open Filter MeasureTheory

namespace KPZ

open DerivativeProof

/-- The derivative disk costs converge jointly with the strong-limit fields. -/
public theorem strong_limit_derivative_disk_cost_converges_holds_of
    (h1 : PeriodicBoxBounds.Stmt) (h2 : StationaryHeightBounds.Stmt)
    (h3 : strong_limit_exists_and_fixed_time_properties.Stmt) :
    strong_limit_derivative_disk_cost_converges.Stmt := by
  intro η Cw hCw Ω _ P _ Z S hS
  obtain ⟨δ, c, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  constructor
  · intro d
    refine ⟨?_, ae_rate_minimum h3 hCw hS d⟩
    filter_upwards [hS.1.1.eventually_gt_atTop 0] with n hn
    exact ae_diskMass (S n) d hn
  · intro k m j times heightTimes disks
    let L := Fin k → KernelSlice
    let H := Fin m → Height
    let C := Fin j → ℝ
    have hL : BorelSpace L := Pi.borelSpace
    have hH : BorelSpace H := Pi.borelSpace
    have hC : BorelSpace C := Pi.borelSpace
    have hLH : BorelSpace (L × H) := inferInstance
    have hLHC : BorelSpace ((L × H) × C) := inferInstance
    have hLHC' : BorelSpace (L × H × C) := inferInstance
    let group (x : L × H × C) : (L × H) × C := ((x.1, x.2.1), x.2.2)
    let ungroup (x : (L × H) × C) : L × H × C := (x.1.1, x.1.2, x.2)
    have hgroup : Continuous group := by unfold group; fun_prop
    have hungroup : Continuous ungroup := by unfold ungroup; fun_prop
    let Y (n : ℕ) (ω : (S n).Ω) : C := fun i =>
      if 2 ≤ (S n).T * ((disks i).times.1.2 - (disks i).times.1.1) then
        derivativeDiskCost (S n) (disks i) ω else 0
    have hY (n : ℕ) : AEMeasurable (Y n) (S n).P :=
      (measurable_pi_iff.2 fun i => measurable_guarded_diskCost (S n) (disks i)).aemeasurable
    have hbase := (tendsto_sliceMinima hS times heightTimes disks).continuous_comp hgroup
    have hclose (i : Fin j) (e : ℝ) (he : 0 < e) :=
      diskCost_error_tendsto hCw h1 h2 hG hS (disks i) he
    have hout := tendstoInDistribution_replace_finite_coordinates hbase hY hclose
    exact hout.continuous_comp hungroup

end KPZ
