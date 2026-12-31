module

import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Sec08.RemovalChange.Independence
public import KPZ.Defs.Noise
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Foundations.Independence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Probability.Freezing

/-!
# Freezing during the reveal in Lemma 8.5

The noise independence argument extends to the larger initial
σ-algebra allowed by `Removal.partRatio.Stmt`. The lower-integral freezing
formula keeps the event in that σ-algebra.
-/

open Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace KPZ.Removal

/-- If the initial σ-algebra contains the exterior noise and is independent of the
noise on `J`, adjoining all noise off `R ⊆ J` preserves independence of the noise on `R`. -/
public theorem ratio_indep_reveal {Ω : Type} {mΩ : MeasurableSpace Ω}
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {H : MeasurableSpace Ω} (hH : H ≤ mΩ) {J R : Set ℝ}
    (hJ : MeasurableSet J) (hR : MeasurableSet R) (hRJ : R ⊆ J)
    (hExt : noiseSigma ξ (Jᶜ ×ˢ Set.univ) ≤ H)
    (hInd : Indep H (noiseSigma ξ (J ×ˢ Set.univ)) P) :
    Indep (H ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)) (noiseSigma ξ (R ×ˢ Set.univ)) P := by
  let B := noiseSigma ξ ((J \ R) ×ˢ Set.univ)
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  have hN := fun S : Set (ℝ × Plane) => Foundations.Regional.noiseSigma_le (R := S) (mΩ := mΩ) hξ
  have hB : B ≤ noiseSigma ξ (J ×ˢ Set.univ) :=
    Foundations.Regional.noiseSigma_mono (Set.prod_mono Set.sdiff_subset (fun _ hp => hp))
  have hC : C ≤ noiseSigma ξ (J ×ˢ Set.univ) :=
    Foundations.Regional.noiseSigma_mono (Set.prod_mono hRJ (fun _ hp => hp))
  have hBC : Indep B C P := KPZ.Removal.indep_split hξ J R
  have hind := KPZ.Removal.indep_join hH (hN _) (hN _)
    (indep_of_indep_of_le_right hInd (sup_le hB hC)) hBC
  have hae : H ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ aeEvents P (H ⊔ B) := by
    refine sup_le (fun A hA => ⟨A, (le_sup_left : H ≤ H ⊔ B) A hA, EventuallyEq.rfl⟩) ?_
    intro A hA
    obtain ⟨A', hm, he⟩ := exterior_ae hξ hJ hR hRJ A hA
    exact ⟨A', (sup_le (hExt.trans le_sup_left) le_sup_right : _ ≤ H ⊔ B) A' hm, he⟩
  exact indep_of_aeEvents (sup_le hH (hN _)) (hN _) hae hind

end KPZ.Removal
