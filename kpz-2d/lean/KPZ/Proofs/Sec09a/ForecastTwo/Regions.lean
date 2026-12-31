module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Function.Floor

/-!
# Observations on slabs in the forecast argument

The crossing and the revealed slab in Step 2 of the proof of Lemma 9.11 have independent
white noise, including when the closed slabs share a time boundary.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- The family of white-noise evaluations supported in a region. -/
@[expose] public def forecastTwo_regionObservation {Ω : Type} (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (S : Set (ℝ × Plane)) (ω : Ω)
    (f : {f : NoiseSpace ⊤ // ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ S → f p = 0}) : ℝ :=
  ξ f.val ω

/-- The generated σ-field is the pullback of the coordinate σ-field. -/
public theorem forecastTwo_regionObservation_comap {Ω : Type} (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (S : Set (ℝ × Plane)) :
    MeasurableSpace.comap (forecastTwo_regionObservation ξ S) inferInstance = noiseSigma ξ S := by
  simp only [noiseSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, iSup_subtype]
  rfl

/-- White noise gives a measurable vector of supported evaluations. -/
public theorem forecastTwo_regionObservation_measurable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (S : Set (ℝ × Plane)) : Measurable (forecastTwo_regionObservation ξ S) :=
  Measurable.of_comap_le ((forecastTwo_regionObservation_comap ξ S).trans_le
    (Foundations.Regional.noiseSigma_le hξ))

/-- The noise σ-fields of two almost disjoint regions are independent. -/
public theorem forecastTwo_indep_regions {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {A B : Set (ℝ × Plane)} (hab : spaceTimeMeasure ⊤ (A ∩ B) = 0) :
    Indep (noiseSigma ξ A) (noiseSigma ξ B) P := by
  let R : Bool → Set (ℝ × Plane) := fun b => if b then B else A
  have hh : ∀ i j, i ≠ j → spaceTimeMeasure ⊤ (R i ∩ R j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change spaceTimeMeasure ⊤ (A ∩ B) = 0
      exact hab
    · change spaceTimeMeasure ⊤ (B ∩ A) = 0
      rwa [inter_comm]
    · exact (hij rfl).elim
  have hind := Foundations.noiseIndependence ⊤ Ω P ξ hξ R hh
  have h := hind.indep (by decide : false ≠ true)
  rwa [show R false = A from rfl, show R true = B from rfl] at h

/-- The overlap of two ordered slabs is contained in a single time slice. -/
public theorem forecastTwo_slab_overlap {a b c d : ℝ} (hbc : b ≤ c) :
    spaceTimeMeasure ⊤ (timeSlab a b ∩ timeSlab c d) = 0 := by
  have hsub : timeSlab a b ∩ timeSlab c d ⊆ {b} ×ˢ (univ : Set Plane) := by
    rintro ⟨r, x⟩ ⟨hr, hr'⟩
    exact ⟨le_antisymm hr.1.2 (hbc.trans hr'.1.1), mem_univ _⟩
  apply measure_mono_null hsub
  rw [spaceTimeMeasure_top]
  change (volume.prod volume) ({b} ×ˢ (univ : Set Plane)) = 0
  rw [Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

end KPZ
