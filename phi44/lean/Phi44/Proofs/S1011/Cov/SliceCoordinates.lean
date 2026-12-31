module

public import Phi44.Statements.S1011.PoissonSlices
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-! Linear coordinates and Fubini for the two slice directions of paper
lines 3128 and 3186. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ENNReal NNReal

/-- Linear coordinates for an axial slice. -/
@[expose] public noncomputable def covariance_axisCoordinates : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  (show ((Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) from
    { toFun := fun q => axisSlicePoint q.1 q.2
      invFun := fun p => (fun i => p i.succ, p 0)
      left_inv := fun ⟨q,t⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun p => funext fun i => by fin_cases i <;> rfl
      map_add' := fun p q => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun c q => funext fun i => by fin_cases i <;> rfl }).toContinuousLinearEquiv

/-- Linear coordinates for a diagonal slice. -/
@[expose] public noncomputable def covariance_diagCoordinates : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  (show ((Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) from
    { toFun := fun q => diagSlicePoint q.1 q.2
      invFun := fun p => (![(p 0 - p 1) / 2, p 2, p 3], (p 0 + p 1) / 2)
      left_inv := fun ⟨q,t⟩ => by
        apply Prod.ext
        · funext i
          fin_cases i
          · change (q 0 + t - (-q 0 + t)) / 2 = q 0
            ring
          · rfl
          · rfl
        · change (q 0 + t + (-q 0 + t)) / 2 = t
          ring
      right_inv := fun p => by
        funext i
        fin_cases i
        · change (p 0 - p 1) / 2 + (p 0 + p 1) / 2 = p 0
          ring
        · change -((p 0 - p 1) / 2) + (p 0 + p 1) / 2 = p 1
          ring
        · rfl
        · rfl
      map_add' := fun p q => by
        funext i
        fin_cases i
        · change p.1 0 + q.1 0 + (p.2 + q.2) = p.1 0 + p.2 + (q.1 0 + q.2)
          ring
        · change -(p.1 0 + q.1 0) + (p.2 + q.2) = -p.1 0 + p.2 + (-q.1 0 + q.2)
          ring
        · rfl
        · rfl
      map_smul' := fun c q => by
        funext i
        fin_cases i
        · change c * q.1 0 + c * q.2 = c * (q.1 0 + q.2)
          ring
        · change -(c * q.1 0) + c * q.2 = c * (-q.1 0 + q.2)
          ring
        · rfl
        · rfl }).toContinuousLinearEquiv

public theorem covariance_axisCoordinates_apply (q : Fin 3 → ℝ) (t : ℝ) :
    covariance_axisCoordinates (q, t) = axisSlicePoint q t := rfl

public theorem covariance_diagCoordinates_apply (q : Fin 3 → ℝ) (t : ℝ) :
    covariance_diagCoordinates (q, t) = diagSlicePoint q t := rfl

private theorem chart_map (e : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ)) :
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map e.toLinearMap volume =
      (c : ℝ≥0∞) • (volume : Measure (Fin 4 → ℝ)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure ((Fin 3 → ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 3 → ℝ)) (volume : Measure ℝ)
  let μ : Measure (Fin 4 → ℝ) := Measure.map e volume
  let : Measure.IsAddHaarMeasure μ := e.isAddHaarMeasure_map _
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume,
    Measure.isAddLeftInvariant_eq_smul μ volume⟩

/-- Every linear slice chart pulls back almost-everywhere properties to
almost-everywhere properties on almost every slice. -/
public theorem covariance_ae_on_slices {P : (Fin 4 → ℝ) → Prop} (e : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ))
    (h : ∀ᵐ p : (Fin 4 → ℝ), P p) :
    ∀ᵐ q : Fin 3 → ℝ, ∀ᵐ t : ℝ, P (e (q, t)) := by
  obtain ⟨c, _, hc⟩ := chart_map e
  have he : Measure.QuasiMeasurePreserving e volume volume := by
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e.toLinearMap volume ≪ volume
    rw [hc]
    exact Measure.smul_absolutelyContinuous
  exact Measure.ae_ae_of_ae_prod (he.ae h)

/-- Integrability and the full Fubini formula in any of the linear coordinates.
The constant is fixed by the chart. -/
public theorem covariance_integral_slices (e : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ)) :
    ∃ B > (0 : ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ∀ F : (Fin 4 → ℝ) → E, Integrable F →
      Integrable (fun z : ((Fin 3 → ℝ) × ℝ) => F (e z)) ∧
        (∫ p, F p) = B • (∫ q : Fin 3 → ℝ, ∫ t : ℝ, F (e (q, t))) := by
  obtain ⟨c, hc, hmap⟩ := chart_map e
  refine ⟨(c : ℝ)⁻¹, inv_pos.mpr hc, ?_⟩
  intro E _ _ _ F hF
  have hc'' : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hG : Integrable (fun z : ((Fin 3 → ℝ) × ℝ) => F (e z)) := by
    apply (integrable_map_measure (μ := volume) ?_ e.continuous.measurable.aemeasurable).mp
    · change Integrable F (Measure.map e.toLinearMap volume)
      rw [hmap]
      exact hF.smul_measure hc''
    · change AEStronglyMeasurable F (Measure.map e.toLinearMap volume)
      rw [hmap]
      exact (hF.smul_measure hc'').aestronglyMeasurable
  refine ⟨hG, ?_⟩
  have hm : AEStronglyMeasurable F (Measure.map e.toLinearMap volume) := by
    rw [hmap]
    exact (hF.smul_measure hc'').aestronglyMeasurable
  have hi := integral_map (μ := volume) e.continuous.measurable.aemeasurable hm
  change (∫ y, F y ∂Measure.map e.toLinearMap volume) = _ at hi
  rw [hmap, integral_smul_measure, ENNReal.coe_toReal] at hi
  rw [← integral_prod _ hG, ← Measure.volume_eq_prod, ← hi, smul_smul,
    inv_mul_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_smul]

end Phi44.Proofs
