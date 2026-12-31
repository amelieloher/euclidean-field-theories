module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Entropy.KL.ReferenceChange
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The localized tilt for TiltRectangleMoments, P2:L5342–5344. -/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

/-- A bounded-density tilt on a measurable image lifts with the same density bound. -/
theorem lift_domination {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (read : Ω → X) (hr : Measurable read)
    (π : Measure X) [IsProbabilityMeasure π] {c : ℝ≥0∞}
    (hπ : π ≤ c • P.map read) :
    ∃ S : Measure Ω, IsProbabilityMeasure S ∧ S.map read = π ∧ S ≤ c • P := by
  let Q := P.map read
  have hread : MeasurePreserving read P Q := ⟨hr, rfl⟩
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr
    inferInstance
  have hπQ : π ≪ Q := (Measure.absolutelyContinuous_of_le hπ).trans
    (Measure.smul_absolutelyContinuous)
  let f := π.rnDeriv Q
  let S := P.withDensity (f ∘ read)
  have hS : S.map read = π := by
    rw [Bg.LawTower.map_withDensity_comp hread (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ hπQ]
  have hSp : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mp (hS ▸ ‹IsProbabilityMeasure π›)
  have hbound : f ≤ᵐ[Q] fun _ => c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) fun s _ _ => ?_
    simpa only [setLIntegral_const, Measure.smul_apply, smul_eq_mul] using
      (Measure.setLIntegral_rnDeriv_le (μ := π) (ν := Q) s).trans (hπ s)
  refine ⟨S, hSp, hS, ?_⟩
  rw [← withDensity_const]
  apply withDensity_mono
  exact (ae_map_iff hr.aemeasurable
    (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const)).mp hbound

/-- The localized run law has the selected marginal and the corresponding entropy budget. -/
theorem lift_entropy {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (read : Ω → X) (hr : Measurable read)
    (π : Measure X) [IsProbabilityMeasure π] {a : ℝ} (ha : 0 ≤ a)
    (hπ : π ≤ ENNReal.ofReal (Real.exp a) • P.map read) :
    ∃ S : Measure Ω, IsProbabilityMeasure S ∧ S.map read = π ∧ S ≪ P ∧
      klDiv S P ≤ ENNReal.ofReal a := by
  obtain ⟨S, hS, hmap, hdom⟩ := lift_domination P read hr π hπ
  refine ⟨S, hS, hmap, (Measure.absolutelyContinuous_of_le hdom).trans
    Measure.smul_absolutelyContinuous, ?_⟩
  simpa using EntropyReferenceChange.proof Ω S S P a ha hdom

end SigmaModel.TiltRectangleMoments
