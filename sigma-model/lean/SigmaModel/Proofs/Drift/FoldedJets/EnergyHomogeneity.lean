module

public import SigmaModel.Proofs.Drift.FoldedJets.EnergyRealization
public import SigmaModel.Proofs.Drift.FoldedJets.HomogeneousDerivative
public import SigmaModel.Proofs.Drift.FoldedJets.ScaledFields

/-!
# Homogeneity of each output graph energy coefficient, L2221 and L2264–2271.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

theorem iterated_deriv_scale_two (f : ℝ → ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => f (2*t)) 0 = (2:ℝ)^m * iteratedDeriv m f 0 := by
  let L : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ (2:ℝ) (by norm_num)).toContinuousLinearEquiv
  have h := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (L 0)) m
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ,map_zero] at h
  have he := congrArg (fun D : (ℝ [×m]→L[ℝ] ℝ) => D (fun _ => 1)) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe] at he
  change iteratedFDeriv ℝ m (fun t => f (2*t)) 0 (fun _ => 1) =
      iteratedFDeriv ℝ m f 0 (fun _ => (2:ℝ) • 1) at he
  rw [ContinuousMultilinearMap.map_smul_univ] at he
  simpa [iteratedDeriv_eq_iteratedFDeriv] using he

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    {d : ℕ} (I : SigmaModel.FormalInput X Y)

theorem energy_homogeneous (m : ℕ) (hm : m ≤ 7) (v : Y → Amb d) (y : Y) :
    driftEvalFormalOuter (PowerSeries.coeff m (I.energyAt y)) ((2:ℝ) • v) =
      (2:ℝ)^m * driftEvalFormalOuter (PowerSeries.coeff m (I.energyAt y)) v := by
  let φ (u : Y → Amb d) : Leg X Y → Amb (d+1) :=
    legValue (pole d) (fun y => liftTail (u y)) 0
  have he (u : Y → Amb d) : inner ℝ (φ u Leg.pole) (φ u Leg.pole) = 1 := by
    simp [φ,legValue,pole]
  have ht (u : Y → Amb d) (y : Y) : inner ℝ (φ u Leg.pole) (φ u (Leg.out y)) = 0 := by
    change inner ℝ (pole d) (liftTail (u y)) = 0
    rw [pole,EuclideanSpace.inner_single_left]
    simp [liftTail]
  have h (u : Y → Amb d) := ((energy_path_taylor I (φ u) (he u) (ht u) y).coeff m hm).2
  change (PowerSeries.coeff m (I.energyAt y)).eval (φ ((2:ℝ) • v)) =
    (2:ℝ)^m * (PowerSeries.coeff m (I.energyAt y)).eval (φ v)
  rw [h,h]
  have ho (z : Y) (g : ℝ) : pathOut (φ ((2:ℝ) • v)) z g = pathOut (φ v) z (2*g) := by
    simp only [φ, path_out_chart, Pi.smul_apply, smul_smul, mul_comm g]
  have hp : energyPath I (φ ((2:ℝ) • v)) y = fun g => energyPath I (φ v) y (2*g) := by
    funext g
    unfold energyPath pathDual pathApply
    simp_rw [ho]
  rw [hp, iterated_deriv_scale_two]
  ring

theorem energy_outer_derivative_zero (m j : ℕ) (hm : m ≤ 7) (hj : j ≠ m)
    [DecidableEq Y] (J : Fin j → Y) (w : Fin j → Amb d) :
    driftDerivative (fun v => ∑ y, driftEvalFormalOuter
      (PowerSeries.coeff m (I.energyAt y)) v) J w = 0 := by
  unfold driftDerivative
  apply homogeneous_derivative_zero _ hj
  intro v
  simp_rw [energy_homogeneous I m hm v, ← Finset.mul_sum]

end

end SigmaModel.DriftFoldedJets
