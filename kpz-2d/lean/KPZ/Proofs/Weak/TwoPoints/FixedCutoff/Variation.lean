module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Densities
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Estimate
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-!
# Paper 1, Remark 6.7, step 1: the bound in total variation at fixed `v`

For `0 < v ≤ 1`: `‖ν - p_1^{⊗2} - v A_1‖_TV ≤ K v^{3/2}`, with `A_1 = twoPointsTorusFirstOrder`.
The three measures are projected, so the variation is the supremum over periodic tests
`|f| ≤ 1` (`projectedPositionVariation`), and each test is bounded by `abs_observation_sub_le`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {l : ℝ≥0∞}

theorem isProjected_combo {ν F A : SignedMeasure (Fin 2 → Plane)} (hν : IsProjectedMeasure l ν)
    (hF : IsProjectedMeasure l F) (hA : IsProjectedMeasure l A) (c : ℝ) :
    IsProjectedMeasure l (ν - F - c • A) := by
  unfold IsProjectedMeasure at *
  change VectorMeasure.mapₗ (R := ℝ) (projectPositions l) (ν - F - c • A) = _
  rw [map_sub, map_sub, map_smul, VectorMeasure.mapₗ_apply, VectorMeasure.mapₗ_apply,
    VectorMeasure.mapₗ_apply, hν, hF, hA]

theorem integrateSigned_combo (ν F A : SignedMeasure (Fin 2 → Plane)) (c : ℝ)
    {f : (Fin 2 → Plane) → ℝ} (hf : Measurable f) (hf1 : ∀ X, |f X| ≤ 1) :
    integrateSigned (ν - F - c • A) f =
      integrateSigned ν f - integrateSigned F f - c * integrateSigned A f := by
  have e1 : integrateSigned (ν - F - c • A) f =
      integrateSigned (ν - F) f - integrateSigned (c • A) f :=
    VectorMeasure.integral_sub_vectorMeasure (OneStep.signedIntegrable_bdd _ hf hf1)
      (OneStep.signedIntegrable_bdd _ hf hf1)
  have e2 : integrateSigned (ν - F) f = integrateSigned ν f - integrateSigned F f :=
    VectorMeasure.integral_sub_vectorMeasure (OneStep.signedIntegrable_bdd _ hf hf1)
      (OneStep.signedIntegrable_bdd _ hf hf1)
  have e3 : integrateSigned (c • A) f = c * integrateSigned A f :=
    VectorMeasure.integral_smul_vectorMeasure f c
  rw [e1, e2, e3]

/-- A projected measure whose integrals of periodic tests `|f| ≤ 1` are at most `B` has total
variation at most `B`. -/
theorem variation_le_of_tests (hl : 1 ≤ l) (hlt : l < ⊤) {ρ : SignedMeasure (Fin 2 → Plane)}
    (hρ : IsProjectedMeasure l ρ) {B : ℝ}
    (hB : ∀ f : (Fin 2 → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
      |integrateSigned ρ f| ≤ B) :
    weightedVariation 1 ρ ≤ ENNReal.ofReal B := by
  obtain ⟨-, -, -, -, -, h⟩ := Foundations.projectedPositionVariation.1 l hl hlt 2
  rw [h ρ hρ 1 measurable_const (fun _ _ _ => rfl) (fun _ => zero_le_one) ⟨1, fun _ => le_rfl⟩]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hp => iSup_le fun h1 => ?_
  exact ENNReal.ofReal_le_ofReal (hB f hf hp h1)

/-- **The bound in total variation at fixed `v`.** -/
theorem variation_observation_sub_le (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ ν : SignedMeasure (Fin 2 → Plane), IsObservation η d v μ P ξ 0 (densityShape 2) ν →
      weightedVariation 1 (ν - twoPointsTorusFree l - v • twoPointsTorusFirstOrder η d l) ≤
        ENNReal.ofReal (K * v ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := abs_observation_sub_le η hd hd1 hl hlt
  refine ⟨K, hK, fun Ω _ P _ ξ hξ v hv hv1 μ hμ ν hν => ?_⟩
  refine variation_le_of_tests hl hlt
    (isProjected_combo hν.1 (isProjected_free hl hlt) (isProjected_firstOrder hd hd1 hl hlt) v)
    fun f hf hp h1 => ?_
  rw [integrateSigned_combo _ _ _ _ hf h1, integrateSigned_free hl hlt hf h1,
    integrateSigned_firstOrder hd hd1 hl hlt hf h1]
  exact h Ω P ξ hξ v hv hv1 μ hμ ν hν f hf hp h1

end KPZ.Weak.TwoPoints.FixedCutoff
