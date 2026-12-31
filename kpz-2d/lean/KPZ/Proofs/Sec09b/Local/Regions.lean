module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Sanity

/-! Regional versions and the exterior/slab product identity used in Step 1
of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v a b : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The noise available for the mass confined to a deterministic disk. -/
@[expose] public def diskRegion (a b d R : ℝ) (o : Plane) : Set (ℝ × Plane) :=
  {p | p.1 ∈ Icc (a + 1) (b - 1) ∩ Icc a b ∧ ‖p.2 - o‖ ≤ R + d / 8}

/-- A fixed-disk mass version along every measurable endpoint kernel. -/
public theorem disk_version (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hab : a < b) (R : ℝ) (o : Plane) :
    ∃ D : (Plane × Plane) × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
        (noiseSigma ξ (diskRegion a b d R o))] D ∧
      ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
        ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω,
          D (z, ω) = restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
            (Kernel.const Ω (Measure.dirac z)) (Metric.closedBall o R) ω := by
  obtain ⟨G, _, hG, hD⟩ :=
    Foundations.diskMassLocality η d v ⊤ hd hv le_top Ω P ξ hξ _ measurableSet_Icc a b hab R
  obtain ⟨D, hm, he⟩ := hD o
  change Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
    (noiseSigma ξ {p : ℝ × Plane | p.1 ∈ Icc (a + 1) (b - 1) ∩ Icc a b ∧
      torusNorm ⊤ (p.2 - o) ≤ R + d / 8})] D at hm
  have hregion : {p : ℝ × Plane | p.1 ∈ Icc (a + 1) (b - 1) ∩ Icc a b ∧
      torusNorm ⊤ (p.2 - o) ≤ R + d / 8} = diskRegion a b d R o := by
    ext p
    simp only [diskRegion, mem_ofPred_eq, torusNorm_top]
  rw [hregion] at hm
  refine ⟨D, hm, fun ν hν => ?_⟩
  let f (z : Plane × Plane) := (o, z)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have H := hG (ν.map f) (Kernel.IsMarkovKernel.map ν hf)
  filter_upwards [H, he ν hν] with ω hω hω'
  rw [Kernel.map_apply _ hf] at hω
  filter_upwards [ae_of_ae_map hf.aemeasurable hω, hω'] with z hz hz'
  rw [← hz']
  simpa only [f, restrictedMass, Kernel.const_apply, lintegral_dirac] using hz

/-- The probability of a jointly measurable event with the exterior frozen is
its integral over the independent slab noise. -/
public theorem freeze_probability {H C : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (hC : C ≤ mΩ) (hind : Indep H C P) {E : Set (Ω × Ω)}
    (hE : MeasurableSet[H.prod C] E) :
    P {ω | (ω, ω) ∈ E} = ∫⁻ ω, P {ω' | (ω, ω') ∈ E} ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  let f : Ω × Ω → ℝ≥0∞ := E.indicator (1 : Ω × Ω → ℝ≥0∞)
  have hf : Measurable[H.prod C] f := by
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    exact measurable_one.indicator hE
  have h := Removal.lintegral_diagonal hH hC hind hf
  have hm : MeasurableSet {ω | (ω, ω) ∈ E} :=
    ((measurable_id'' hH).prodMk (measurable_id'' hC)) hE
  have he (ω : Ω) : MeasurableSet {ω' | (ω, ω') ∈ E} :=
    (measurable_const.prodMk (measurable_id'' hC)) hE
  have hl : (fun ω => f (ω, ω)) = {ω | (ω, ω) ∈ E}.indicator 1 := by
    classical
    funext ω
    simp only [f, indicator_apply, Pi.one_apply, mem_ofPred_eq]
  have hr (ω : Ω) : (fun ω' => f (ω, ω')) = {ω' | (ω, ω') ∈ E}.indicator 1 := by
    classical
    funext ω'
    simp only [f, indicator_apply, Pi.one_apply, mem_ofPred_eq]
  rw [hl, lintegral_indicator_one hm] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  rw [hr, lintegral_indicator_one (he ω)]

end KPZ.IntervalLocal
