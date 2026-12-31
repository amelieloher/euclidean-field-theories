module

public import KPZ.Proofs.Sec06.Expansion.FreeTransferL1
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.Expansion.FreeMarginals
import Mathlib.MeasureTheory.Constructions.Pi

/-! Free Gaussian marginals in the smoothing units of Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory

namespace KPZ.Expansion

public theorem freePositionLaw_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (freePositionLaw t).map (fun x : Plane => a⁻¹ • x) = freePositionLaw (t/a^2) := by
  rw [freePositionLaw_eq_maximiser ht, freePositionLaw_eq_maximiser (by positivity)]
  convert OneStep.maximiser_rescale ha ht (0 : Height) using 2
  ext x
  simp only [ContinuousMap.zero_apply]

public theorem freeTupleLaw_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    (freeTupleLaw n t).map (fun X => a⁻¹ • X) = freeTupleLaw n (t/a^2) := by
  let _ := freePositionLaw_probability ht
  simp only [freeTupleLaw]
  rw [show (fun X : Fin n → Plane => a⁻¹ • X) = fun X i => a⁻¹ • X i from rfl,
    Measure.pi_map_pi (fun i : Fin n => (continuous_const_smul a⁻¹).measurable.aemeasurable)]
  simp_rw [freePositionLaw_rescale ha ht]

/-- Pulling a function back to a retained subtuple and changing length units
pushes the Gaussian law to the smaller tuple at the rescaled time. -/
public theorem freeTupleLaw_rescale_marginal {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {m n : ℕ} (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun X : Fin n → Plane => fun i => a⁻¹ • X (e i))
      (freeTupleLaw n t) (freeTupleLaw m (t/a^2)) := by
  let _ := freePositionLaw_probability ht
  have he : Measurable (fun X : Fin n → Plane => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have heq : (freeTupleLaw n t).map (fun X => X ∘ e) = freeTupleLaw m t :=
    product_sample_marginal (freePositionLaw t) e
  have hs : Measurable (fun X : Fin m → Plane => a⁻¹ • X) :=
    (continuous_const_smul a⁻¹).measurable
  refine ⟨hs.comp he, ?_⟩
  rw [show (fun X : Fin n → Plane => fun i => a⁻¹ • X (e i)) =
    (fun Y : Fin m → Plane => a⁻¹ • Y) ∘ (fun X => X ∘ e) from rfl,
    ← Measure.map_map hs he,heq,freeTupleLaw_rescale ha ht]

end KPZ.Expansion
