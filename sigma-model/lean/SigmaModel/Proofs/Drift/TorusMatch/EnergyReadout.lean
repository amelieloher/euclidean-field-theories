module

public import SigmaModel.Proofs.Drift.TorusMatch.EnergyParametric
public import SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedJets

/-!
# Kinetic chart coefficients depend only on the tangent Gram matrix,
L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowExpansionAux LowExpansionAux.FormalInput
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem out_inner_chart {n : ℕ} (φ : Leg X Y → Amb n)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0)
    (x y : Y) (g : ℝ) :
    inner ℝ (pathOut φ x g) (pathOut φ y g) =
      Real.sqrt (1-g^2*inner ℝ (φ (.out x)) (φ (.out x))) *
      Real.sqrt (1-g^2*inner ℝ (φ (.out y)) (φ (.out y))) +
        g^2*inner ℝ (φ (.out x)) (φ (.out y)) := by
  have hx : inner ℝ (φ (.out x)) (φ Leg.pole) = 0 := (real_inner_comm _ _).trans (ht x)
  unfold pathOut
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    he,ht,hx,mul_zero,zero_add,add_zero,mul_one]
  ring

private theorem energy_readout_congr (I : FormalInput X Y) {n n' : ℕ}
    (φ : Leg X Y → Amb n) (ψ : Leg X Y → Amb n')
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0)
    (he' : inner ℝ (ψ Leg.pole) (ψ Leg.pole) = 1)
    (ht' : ∀ y, inner ℝ (ψ Leg.pole) (ψ (.out y)) = 0)
    (hGram : ∀ x y, inner ℝ (φ (.out x)) (φ (.out y)) =
      inner ℝ (ψ (.out x)) (ψ (.out y))) (y : Y) (j : ℕ) (hj : j ≤ 7) :
    (PowerSeries.coeff j (I.energyAt y)).eval φ =
      (PowerSeries.coeff j (I.energyAt y)).eval ψ := by
  have h (g : ℝ) : pathEnergy I φ y g = pathEnergy I ψ y g := by
    unfold pathEnergy pathDual pathApply
    simp only [tsum_fintype,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    simp only [out_inner_chart φ he ht,out_inner_chart ψ he' ht',hGram]
  rw [(path_energy_taylor I φ he ht y).coeff j hj |>.2,
    (path_energy_taylor I ψ he' ht' y).coeff j hj |>.2,funext h]

/-- The moving kinetic coefficients are evaluated in the rotated tangent
coordinates without changing their Taylor coefficients. -/
theorem energy_moving_readout (I : FormalInput X Y) {d : ℕ} (v : Y → Amb d)
    (o y : Y) (j : ℕ) (hj : j ≤ 7) :
    (fun g => (PowerSeries.coeff j (I.energyAt y)).eval
      (movingLegs (commonPole d) (pad ∘ v) 0 o g)) =ᶠ[𝓝 0]
      fun g => driftEvalFormalOuter (PowerSeries.coeff j (I.energyAt y))
        (relativePath v o (g^2)) := by
  have he : inner ℝ (commonPole d) (commonPole d) = 1 := by
    rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
  have hsmall : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖pad (v o)‖^2 ≤ 1 :=
    ((show ContinuousAt (fun g : ℝ => g^2*‖pad (v o)‖^2) 0 by fun_prop
      ).eventually_lt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [hsmall,moving_legs_tangent (commonPole d) he (pad ∘ v)
    (fun y => pad_tangent_eq (v y)) (0 : X → Amb (d+1)) o] with g hg ht
  unfold driftEvalFormalOuter
  apply energy_readout_congr I _ _ ht.1 ht.2 he (fun _ => pad_tangent_eq _) _ y j hj
  intro x y
  change inner ℝ (anchorField (commonPole d) (pad (v o)) (pad (v x)) g)
      (anchorField (commonPole d) (pad (v o)) (pad (v y)) g) =
    inner ℝ (pad (relativePath v o (g^2) x)) (pad (relativePath v o (g^2) y))
  rw [rotatedTangent_gram he (pad_tangent_eq _) (pad_tangent_eq _) (pad_tangent_eq _) hg,
    pad_rotated,pad_rotated,rotatedTangent_sq,rotatedTangent_sq]
  rfl

end SigmaModel.DriftTorusMatch
