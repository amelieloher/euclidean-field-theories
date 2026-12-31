module

public import KPZ.Defs.Noise
public import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Independence
import KPZ.Proofs.Foundations.Probability.Freezing

/-! Independence and measurable events for white noise on planar regions. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- Events of the noise on a finite union of regions agree a.e. with events of the join of the
σ-algebras of the noise on the pieces. -/
public theorem exists_event_of_noiseSigma_iUnion {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P :
  Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {ι : Type} [Finite ι] [Nonempty ι] (R : ι → Set (ℝ × Plane)) (hR : ∀ i, MeasurableSet (R i))
    (A : Set Ω) (hA : MeasurableSet[noiseSigma ξ (⋃ i, R i)] A) :
    ∃ A' : Set Ω, MeasurableSet[⨆ i, noiseSigma ξ (R i)] A' ∧ A =ᵐ[P] A' := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have h := KPZ.Foundations.noiseGeneration l Ω P ξ hξ (fun n => R (e n)) (fun n => hR _) A
    (by rwa [he.iUnion_comp])
  rwa [he.iSup_comp (g := fun i => noiseSigma ξ (R i))] at h

public theorem indep_noiseSigma_compl {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (J : Set ℝ) :
    Indep (noiseSigma ξ (Jᶜ ×ˢ univ)) (noiseSigma ξ (J ×ˢ univ)) P := by
  let S : Bool → Set (ℝ × Plane) := fun b => (if b then J else Jᶜ) ×ˢ univ
  apply (Foundations.noiseIndependence l Ω P ξ hξ S ?_).indep Bool.false_ne_true
  intro i j hij
  have he : S i ∩ S j = ∅ := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact eq_empty_iff_forall_notMem.2 fun _ hp => hp.1.1 hp.2.1
    · exact eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.1 hp.1.1
    · exact (hij rfl).elim
  rw [he, measure_empty]

/-- Replace the fresh noise by an independent copy inside an integral over an event of
the conditioning σ-algebra. -/
public theorem lintegral_diagonal_of_indep {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    {F : Ω × Ω → ℝ≥0∞} (hF : Measurable[H.prod C] F)
    {A : Set Ω} (hA : MeasurableSet[H] A) :
    (∫⁻ ω in A, F (ω, ω) ∂P) = ∫⁻ ω in A, ∫⁻ ω', F (ω, ω') ∂P ∂P := by
  let ν : @Measure Ω C := @Measure.map Ω Ω mΩ C id P
  have h := (@Foundations.freezing Ω Ω mΩ C P _ id (measurable_id'' hC)
    ν rfl H hH (by simpa only [MeasurableSpace.comap_id] using hind)).1 F hF A hA
  refine h.trans (lintegral_congr fun ω => ?_)
  have hsection : Measurable[C] (fun y => F (ω, y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact @lintegral_map Ω Ω mΩ C P _ id hsection (measurable_id'' hC)

end KPZ
