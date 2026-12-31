module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Independence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Rough.Projection

/-!
# Lemma 8.6: the log of a mass is measurable for the noise on the covering intervals

Source: the proof of Lemma 8.6 ("Given the noise on all but one interval ...").
A mass of the deterministic law `δ_{(x,y)}` with active set `I ⊆ ⋃_i K_i` depends only on the
noise in `⋃_i K_i × ℝ²` (`Foundations.Locality`), and that σ-algebra is generated, up to null sets,
by the σ-algebras of the noise on the pieces (`Foundations.NoiseGeneration`). Hence `log M^I` is
almost surely equal to a function measurable for `⨆_i σ(ξ | K_i × ℝ²)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

/-- **The log of a deterministic mass is measurable for the noise on the covering pieces.**
If `I ⊆ ⋃_i K_i`, then `log M^I_{δ_{(x,y)}}` is almost surely equal to a function measurable for
`⨆_i σ(ξ | K_i × ℝ²)`. -/
theorem exists_measurable_log_mass {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {ι : Type} [Finite ι] [Nonempty ι] (K : ι → Set ℝ) (hK : ∀ i, MeasurableSet (K i))
    {I : Set ℝ} (hI : MeasurableSet I) (hIK : I ⊆ ⋃ i, K i) {s t : ℝ} (hst : s < t)
    (x y : Plane) :
    ∃ f : Ω → ℝ, Measurable[⨆ i, noiseSigma ξ (K i ×ˢ Set.univ)] f ∧
      (fun ω => Real.log (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal)
        =ᵐ[P] f := by
  obtain ⟨g, hg, hgν⟩ := KPZ.Foundations.locality η d v l hd hv hdl Ω P ξ hξ I hI s t hst
    (fun _ => Set.univ) (fun _ => isClosed_univ)
  have h := hgν (Kernel.const Ω (Measure.dirac (x, y))) inferInstance
  set R0 : Set (ℝ × Plane) := {p | p.1 ∈ I ∩ Set.Icc s t ∧
    ∃ b ∈ (Set.univ : Set Plane), torusNorm l (p.2 - b) ≤ d / 8} with hR0
  have hsub : R0 ⊆ ⋃ i, K i ×ˢ (Set.univ : Set Plane) := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hIK hp.1.1)
    exact Set.mem_iUnion.2 ⟨i, hi, Set.mem_univ _⟩
  have hmono : noiseSigma ξ R0 ≤ noiseSigma ξ (⋃ i, K i ×ˢ (Set.univ : Set Plane)) :=
    KPZ.Foundations.Regional.noiseSigma_mono hsub
  have hφ : Measurable[noiseSigma ξ R0] (fun ω => g ((x, y), ω)) := by
    have h1 : @Measurable Ω ((Plane × Plane) × Ω) (noiseSigma ξ R0)
        ((inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R0))
        (fun ω : Ω => (((x, y) : Plane × Plane), ω)) :=
      @Measurable.prodMk Ω (noiseSigma ξ R0) (Plane × Plane) Ω _ (noiseSigma ξ R0)
        (fun _ => (x, y)) id measurable_const measurable_id
    exact hg.comp h1
  have hφ' : Measurable[noiseSigma ξ (⋃ i, K i ×ˢ (Set.univ : Set Plane))]
      (fun ω => Real.log (g ((x, y), ω)).toReal) :=
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hφ.mono hmono le_rfl)))
  obtain ⟨f, hf, hff⟩ := exists_measurable_ae_eq_of_events (P := P) hφ'
    (fun A hA => KPZ.exists_event_of_noiseSigma_iUnion hξ.toIsWhiteNoise (fun i => K i ×ˢ Set.univ)
      (fun i => (hK i).prod MeasurableSet.univ) A hA)
  refine ⟨f, hf, ?_⟩
  have hmass : mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) =ᵐ[P]
      fun ω => g ((x, y), ω) := by
    have e1 : tubeMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) (fun _ => Set.univ) =
        mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) := by
      rw [tubeMass_const, restrictedMass_univ]
    rw [e1] at h
    filter_upwards [h] with ω hω
    rw [hω, Kernel.const_apply]
    refine lintegral_dirac' _ ?_
    have h2 : Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
        (noiseSigma ξ R0)] g := hg
    exact @Measurable.comp _ _ _ _ _ _ _ _ h2 (measurable_id.prodMk measurable_const)
  filter_upwards [hmass, hff] with ω h1 h2
  rw [h1]
  exact h2

end KPZ.Rough
