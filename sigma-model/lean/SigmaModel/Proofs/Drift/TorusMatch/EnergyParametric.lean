module

public import SigmaModel.Proofs.Drift.TorusMatch.EnergyFrame
import all SigmaModel.Proofs.Drift.TorusMatch.EnergyFrame
import all SigmaModel.Proofs.Drift.TorusMatch.FrameCumulant
import all SigmaModel.Proofs.Step.LowExpansion.JointTaylor
import all SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
import SigmaModel.Proofs.Drift.TorusMatch.DiagonalUniqueness

/-!
# Kinetic coefficient smoothness under the moving chart, L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowExpansionAux LiftFlatScore
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

private theorem time_parameter_smooth {H : ℝ → ℝ → ℝ} {j r : ℕ}
    (h : ContDiffAt ℝ (j+r) (Function.uncurry H) (0,0)) :
    ContDiffAt ℝ r (fun z => iteratedDeriv j (fun t => H t z) 0) 0 := by
  let K := ∑ i ∈ Finset.range (j+r+1), ‖iteratedFDeriv ℝ i (Function.uncurry H) (0,0)‖
  have hJ : LiftFlatScore.JetAt (j+r) (Function.uncurry H) (0,0) K := by
    refine ⟨h,?_⟩
    intro i hi
    exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (Function.uncurry H) (0,0)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have hs := (timeDerivative_jet (p := j) (r := r) hJ).smooth
  have hp := hs.comp 0
    (show ContDiffAt ℝ r (fun z : ℝ => ((0:ℝ),z)) 0 by fun_prop)
  have hnear := h.eventually (by exact_mod_cast ENat.natCast_ne_top (j+r))
  have hnear' : ∀ᶠ z : ℝ in 𝓝 0,
      ContDiffAt ℝ (j+r) (Function.uncurry H) (0,z) :=
    ((show ContinuousAt (fun z : ℝ => ((0:ℝ),z)) 0 by fun_prop).tendsto.eventually hnear)
  apply hp.congr_of_eventuallyEq
  filter_upwards [hnear'] with z hz
  exact (timeDerivative_eq (F := H) (p := j)
    (hz.of_le (by exact_mod_cast Nat.le_add_right j r))).symm

/-- The evaluated kinetic Taylor coefficients are smooth functions of
a smooth moving tangent readout. -/
theorem energy_coefficient_smooth {n : ℕ} (I : FormalInput X Y)
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ 7 (fun g => φ g a) 0)
    (hframe : ∀ᶠ g : ℝ in 𝓝 0, inner ℝ (φ g Leg.pole) (φ g Leg.pole) = 1 ∧
      ∀ y, inner ℝ (φ g Leg.pole) (φ g (.out y)) = 0)
    (y : Y) (j : ℕ) (hj : j ≤ 5) :
    ContDiffAt ℝ 2 (fun g => (PowerSeries.coeff j (I.energyAt y)).eval (φ g)) 0 := by
  let H (t g : ℝ) := pathEnergy I (φ g) y t
  have hH : ContDiffAt ℝ (j+2 : ℕ) (Function.uncurry H) (0,0) :=
    (joint_energy_smooth I φ hφ y).of_le (by exact_mod_cast (show j+2 ≤ 7 by omega))
  have hs := (time_parameter_smooth (j := j) (r := 2) hH).div_const (j.factorial:ℝ)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hframe] with g hg
  have h := path_energy_taylor I (φ g) hg.1 hg.2 y
  simpa only [H,div_eq_mul_inv,mul_comm] using (h.coeff j (by omega)).2

/-- The second and fourth kinetic energy coefficients obey the moving
frame identity. -/
theorem energy_frame_jets {n : ℕ} (I : FormalInput X Y)
    (e : Amb n) (he : inner ℝ e e = 1) (v : Y → Amb n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hZ : ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (I.energyAt y)).eval (legValue e v 0) = 0)
    (hZ' : ∀ᶠ g : ℝ in 𝓝 0, ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (I.energyAt y)).eval (movingLegs e v 0 o g) = 0) :
    (PowerSeries.coeff 2 (I.energyAt y)).eval (legValue e v 0) =
      (PowerSeries.coeff 2 (I.energyAt y)).eval (movingLegs e v 0 o 0) ∧
      2*(PowerSeries.coeff 4 (I.energyAt y)).eval (legValue e v 0) =
        iteratedDeriv 2 (fun g => (PowerSeries.coeff 2 (I.energyAt y)).eval
          (movingLegs e v 0 o g)) 0 +
          2*(PowerSeries.coeff 4 (I.energyAt y)).eval (movingLegs e v 0 o 0) := by
  let a := (PowerSeries.coeff 2 (I.energyAt y)).eval (legValue e v 0)
  let b := (PowerSeries.coeff 4 (I.energyAt y)).eval (legValue e v 0)
  let F (g : ℝ) := (PowerSeries.coeff 2 (I.energyAt y)).eval (movingLegs e v 0 o g)
  let G (g : ℝ) := (PowerSeries.coeff 4 (I.energyAt y)).eval (movingLegs e v 0 o g)
  have hφ (z : Leg X Y) : ContDiffAt ℝ 7 (fun g => movingLegs e v 0 o g z) 0 := by
    cases z with
    | pole => exact chartSpin_smooth e (v o) 7
    | out x => exact anchorField_smooth e (v o) (v x) 7
    | noise x => exact contDiffAt_const
  have hF : ContDiffAt ℝ 2 F 0 :=
    energy_coefficient_smooth I _ hφ (moving_legs_tangent e he v hv 0 o) y 2 (by decide)
  have hG : ContDiffAt ℝ 2 G 0 :=
    energy_coefficient_smooth I _ hφ (moving_legs_tangent e he v hv 0 o) y 4 (by decide)
  have h := energy_frame_remainder I e he v hv o y hZ hZ'
  have hc : ContDiffAt ℝ 2 (fun g : ℝ => a+g^2*b-(F g+g^2*G g)) 0 := by
    fun_prop
  have hd := punctured_taylor_zero (r := 2) (p := 3) hc h (by decide)
  have h₁ : ContDiffAt ℝ 2 (fun g : ℝ => a+g^2*b) 0 := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun g : ℝ => F g+g^2*G g) 0 := by fun_prop
  have hD (j : ℕ) (hj : j ≤ 2) :
      iteratedDeriv j (fun g : ℝ => a+g^2*b) 0 =
        iteratedDeriv j (fun g : ℝ => F g+g^2*G g) 0 := by
    have hz := hd j hj
    change iteratedDeriv j (fun g : ℝ => a+g^2*b-(F g+g^2*G g)) 0 = 0 at hz
    rw [iteratedDeriv_fun_sub (h₁.of_le (by exact_mod_cast hj))
      (h₂.of_le (by exact_mod_cast hj))] at hz
    exact sub_eq_zero.mp hz
  exact scalar_mean_jets Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hF hG hD

end SigmaModel.DriftTorusMatch

