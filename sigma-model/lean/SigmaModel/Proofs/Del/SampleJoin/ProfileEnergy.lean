module

public import SigmaModel.Proofs.Geom.Energy.Round
public import SigmaModel.Proofs.JoinCont.DeleteOne.EnergyIsometry
public import SigmaModel.Proofs.JoinCont.Port.Two.TargetIsometry
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Energy of a shifted round profile in DelSampleJoin

The profile energy bound is uniform in the source and target frames, in its
centre and in its positive scale, P2:L4509–4511.
-/

public section

namespace SigmaModel.DelSampleJoin

open MeasureTheory JoinContDeleteOne

theorem profile_energy_upper {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D t : ℝ}, 1 ≤ D → 0 < t →
      ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2) (S : Set E2),
      joinContEnergy
        (fun x => O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (x + z))) S ≤
          4 * Real.pi + C / D ^ 2 := by
  obtain ⟨C, hC, hround⟩ := InsertionRoundEnergy.proof ψ hψ
  refine ⟨C, hC, fun {D t} hD ht A O z S => ?_⟩
  let v := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
  have hv := (hround D t hD ht).1
  let F : E2 → E2 := fun x => A (x + z)
  have hvA : insertionProfile ψ (D * t) t A.toContinuousLinearEquiv =
      fun x => v (A x) := by
    funext x
    simp [v, insertionProfile, A.norm_map]
  have hden (x : E2) :
      insertionEnergyDensity (fun y =>
        O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (y + z))) x =
          insertionEnergyDensity v (F x) := by
    rw [JoinContContract.density_isometry, hvA]
    simp only [F]
    simpa only [sub_neg_eq_add] using
      (insertionEnergyDensity_comp_sub (fun y => v (A y)) (-z) x).trans
        (insertionEnergyDensity_comp_isometry v A (x - (-z)))
  have hpres : MeasurePreserving F volume volume :=
    A.measurePreserving.comp (measurePreserving_add_right volume z)
  let e : E2 ≃ₜ E2 := (Homeomorph.addRight z).trans A.toHomeomorph
  have hint : Integrable (fun x => insertionEnergyDensity v (F x)) volume :=
    (hpres.integrable_comp_emb e.measurableEmbedding).mpr hv
  have hmass : (∫ x, insertionEnergyDensity v (F x)) = insertionEnergy v :=
    hpres.integral_comp e.measurableEmbedding _
  unfold joinContEnergy
  simp only [hden]
  refine (integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun x => by
      unfold insertionEnergyDensity
      positivity) hint).trans ?_
  rw [hmass]
  exact (hround D t hD ht).2.2

end SigmaModel.DelSampleJoin
