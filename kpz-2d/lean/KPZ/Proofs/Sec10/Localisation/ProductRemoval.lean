module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Defs.StationaryLaw
public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Closed.RemovalPartEvents

/-! Removal estimates on the independent product space used in
Steps 2 and 3 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

/-- Removing the middle halves of a fixed number of short intervals changes
path event probabilities by the iterated square root. -/
public theorem product_removal (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {d v : ℝ}, TwoSidedWindow Cw d v → 8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ (μ : Measure Height) [IsProbabilityMeasure μ],
      ∀ (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
      ∀ {I : Set ℝ} {s u : ℝ}, s < u → MeasurableSet I → Bornology.IsBounded I →
      ∀ (a b : Fin k → ℝ), (∀ i, s ≤ a i ∧ a i < b i ∧ b i ≤ u ∧ b i - a i ≤ 4) →
      ∀ E : Set Path, MeasurableSet E →
        let Q := μ.prod P
        let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
        let ν := κ.comap (Prod.fst : Height × Ω → Height) measurable_fst
        sampledLaw η d v Q ζ I s u ν (Prod.snd ⁻¹' E) ≤
          ENNReal.ofReal C *
            sampledLaw η d v Q ζ (I \ ⋃ i, middleHalf (a i) (b i)) s u ν (Prod.snd ⁻¹' E) ^
              ((2 : ℝ)⁻¹ ^ k) := by
  obtain ⟨C, hC, hrem⟩ := removal_partEvents η Cw hw₁ k
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ l ξ hξ d v hw hl₈ hdl μ _ κ _ I s u hsu hI hIb a b hab E hE Q ζ ν
  have hζ : IsRegularWhiteNoise l ζ Q := Foundations.StationaryProof.product_noise hξ μ
  have hInd (i : Fin k) :
      Indep (MeasurableSpace.comap (fun q => ν q) inferInstance ⊔
        noiseSigma ζ ((Icc (a i) (b i))ᶜ ×ˢ univ))
        (noiseSigma ζ (Icc (a i) (b i) ×ˢ univ)) Q := by
    have hνm : Measurable (fun q => ν q) := ν.measurable
    have hA : MeasurableSpace.comap (fun q => ν q) inferInstance ≤ MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance := by
      change MeasurableSpace.comap ((fun h => κ h) ∘ (Prod.fst : Height × Ω → Height)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono κ.measurable.comap_le
    refine StationaryRemovalProof.indep_join_left hνm.comap_le
      (Regional.noiseSigma_le hζ.toIsWhiteNoise) (Regional.noiseSigma_le hζ.toIsWhiteNoise)
      (KPZ.indep_noiseSigma_compl hζ.toIsWhiteNoise _) ?_
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (Foundations.StationaryProof.product_indep hξ μ univ)
        (sup_le (Regional.noiseSigma_mono (subset_univ _))
          (Regional.noiseSigma_mono (subset_univ _)))) hA
  have hfin (m : ℕ) (_hm : m ≤ k) :
      ∀ᵐ ω ∂Q, mass η d v ζ (I \ ⋃ (i : Fin k) (_ : i.val < m), middleHalf (a i) (b i)) s u ν ω ≠ 0 ∧
        mass η d v ζ (I \ ⋃ (i : Fin k) (_ : i.val < m), middleHalf (a i) (b i)) s u ν ω ≠ ⊤ := by
    have hj : MeasurableSet (I \ ⋃ (i : Fin k) (_ : i.val < m), middleHalf (a i) (b i)) :=
      hI.diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurableSet_Icc)
    simpa only [mass_eq_pathMass] using
      StationaryRemovalProof.mass_positive_finite_product hξ hw.d_pos hw.v_pos.le hdl μ κ hj s u
        (G := 1) measurable_one (fun _ => zero_lt_one) (fun _ => le_rfl)
  let A : Set ((Height × Ω) × Path) := Prod.snd ⁻¹' E
  exact (hrem d v hw.toWindow l hl₈ hdl _ Q ζ hζ I s u hsu hI hIb ν inferInstance a b
    hab hInd hfin A A (measurable_snd hE) EventuallyEq.rfl).2

end KPZ.LocalisationProof
