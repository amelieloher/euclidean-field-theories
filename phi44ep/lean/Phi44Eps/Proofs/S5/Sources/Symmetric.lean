module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# The free state without source is symmetric

Paper `paper/phi44eps.tex`, line 2820. The free laws in boxes without source are invariant under `φ ↦ -φ`, and so is their limit.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Sources

private theorem boxLaw_zero_map_neg {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) :
    (boxLaw g b J Λ 0).map (fun φ => -φ) = boxLaw g b J Λ 0 := by
  have hm : Measurable fun φ : Field => -φ := measurable_neg
  have h1 : (fun φ : Field => -φ) ∘ extendZero Λ = extendZero Λ ∘ fun φ : Λ → ℝ => -φ := by
    funext φ x
    by_cases hx : x ∈ Λ <;> simp [extendZero, hx]
  have h2 : (finiteLaw g b J Λ 0).map (fun φ => -φ) = finiteLaw g b J Λ 0 :=
    (ferroLaw_map_neg hg b (kernelMatrix J Λ) 0).trans (by rw [neg_zero]; rfl)
  rw [boxLaw, Measure.map_map hm (measurable_extendZero Λ), h1, ← Measure.map_map (measurable_extendZero Λ) measurable_neg, h2]

/-- The free state without source is symmetric. -/
theorem freeState_map_neg {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} (H : FreeStateExists g b J 0) :
    (freeState g b J 0).map (fun φ => -φ) = freeState g b J 0 := by
  have hm : Measurable fun φ : Field => -φ := measurable_neg
  have hP := H.1
  refine (freeState_eq_of_isFreeState hg ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 H.1, fun s F hF hb => ?_⟩).symm
  have hb' : ExpBounded fun z : s → ℝ => F (-z) := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun z => by simpa only [Pi.neg_apply, abs_neg] using hC (-z)⟩
  obtain ⟨h1, h2, h3⟩ := H.2 s (fun z => F (-z)) (hF.comp continuous_neg) hb'
  have hFm : Measurable fun φ : Field => F (restrictTo s φ) := (hF.comp (continuous_restrictTo s)).measurable
  refine ⟨?_, ?_, ?_⟩
  · exact (integrable_map_measure hFm.aestronglyMeasurable hm.aemeasurable).2 h1
  · filter_upwards [h2] with n hn
    rw [← boxLaw_zero_map_neg hg]
    exact (integrable_map_measure hFm.aestronglyMeasurable hm.aemeasurable).2 hn
  · rw [integral_map hm.aemeasurable hFm.aestronglyMeasurable]
    refine h3.congr fun n => ?_
    change _ = ∫ φ, F (restrictTo s φ) ∂boxLaw g b J (box n) 0
    rw [← boxLaw_zero_map_neg hg, integral_map hm.aemeasurable hFm.aestronglyMeasurable]
    rfl

end Phi44Eps.Proofs.Sources
