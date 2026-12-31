import YMFlowBridge.Statements.Group
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Proof of T0e

The matrix-preserving group equivalence transports normalized Haar measure.
The field map acts by this equivalence in every link coordinate.
-/

namespace Bridge.T0e

open MeasureTheory YMFlow

private theorem continuous_toEl (n : ℕ) : Continuous (@toEl n) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem measurePreserving_toEl (n : ℕ) :
    MeasurePreserving (@toEl n) (haarSU (n + 2)) (G n).probHaar := by
  haveI : (haarSU (n + 2)).IsHaarMeasure := by unfold haarSU; infer_instance
  haveI := isProbabilityMeasure_haarSU (n + 2)
  exact MonoidHom.measurePreserving (f := (elEquiv n).toMonoidHom)
    (continuous_toEl n) (elEquiv n).surjective (by rw [measure_univ, measure_univ])

theorem proof : T0e.Stmt := by
  intro n
  have h := measurePreserving_toEl n
  refine ⟨h.map_eq, fun L => ?_⟩
  haveI : SigmaFinite ((haarSU (n + 2)).map (@toEl n)) := by rw [h.map_eq]; infer_instance
  unfold haarField read YM.Wilson.prior
  rw [Measure.pi_map_pi (fun _ => h.measurable.aemeasurable)]
  simp only [h.map_eq]

end Bridge.T0e
