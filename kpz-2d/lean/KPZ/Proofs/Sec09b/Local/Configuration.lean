module

public import KPZ.Defs.Sec09b.OneInterval
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Configuration-space representatives of regional observables in
Step 4 of the proof of Lemma 9.22. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The coordinates tested by the noise in one region. -/
public abbrev RegionalConfig (S : Set (ℝ × Plane)) := {h : NoiseSpace ⊤ // SupportedIn h S} → ℝ

/-- Restrict a configuration to the tests supported in a region. -/
@[expose] public def regionalConfig (S : Set (ℝ × Plane)) (ζ : NoiseSpace ⊤ → ℝ) : RegionalConfig S :=
  fun h => ζ h.1

public theorem measurable_regionalConfig (S : Set (ℝ × Plane)) : Measurable (regionalConfig S) :=
  Measurable.of_eval fun h => measurable_pi_apply h.1

private theorem noiseSigma_comap (S : Set (ℝ × Plane)) :
    noiseSigma ξ S = (inferInstance : MeasurableSpace (RegionalConfig S)).comap
      (regionalConfig S ∘ noiseConfig ξ) := by
  change (⨆ h, ⨆ _ : SupportedIn h S, MeasurableSpace.comap (ξ h) inferInstance) = _
  change _ = (⨆ h : {h : NoiseSpace ⊤ // SupportedIn h S},
    MeasurableSpace.comap (fun f : RegionalConfig S => f h) inferInstance).comap _
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  apply le_antisymm
  · exact iSup_le fun h => iSup_le fun hs =>
      le_iSup_of_le (⟨h, hs⟩ : {h : NoiseSpace ⊤ // SupportedIn h S}) le_rfl
  · exact iSup_le fun h => le_iSup_of_le h.1 (le_iSup_of_le h.2 le_rfl)

/-- Extend a regional observable to all configurations while preserving agreement
on the tests in that region. -/
public theorem factor_region {Z : Type} [MeasurableSpace Z] [Nonempty Z] [StandardBorelSpace Z]
    {S : Set (ℝ × Plane)} {f : Ω → Z} (hf : Measurable[noiseSigma ξ S] f) :
    ∃ g : RegionalConfig S → Z, Measurable g ∧ f = g ∘ regionalConfig S ∘ noiseConfig ξ := by
  rw [noiseSigma_comap] at hf
  obtain ⟨g, hg, he⟩ := hf.exists_eq_measurable_comp
  exact ⟨g, hg, he⟩

/-- Factor a function of two regional observables through two separate coordinate
restrictions. This form only needs agreement on the tests supported in either region. -/
public theorem factor_two_regions {Z : Type} [MeasurableSpace Z] [Nonempty Z] [StandardBorelSpace Z]
    {S T : Set (ℝ × Plane)} {f : Ω → Z} (hf : Measurable[noiseSigma ξ S ⊔ noiseSigma ξ T] f) :
    ∃ g : RegionalConfig S × RegionalConfig T → Z, Measurable g ∧
      ∀ ω, f ω = g (regionalConfig S (noiseConfig ξ ω), regionalConfig T (noiseConfig ξ ω)) := by
  let coord (ω : Ω) := (regionalConfig S (noiseConfig ξ ω), regionalConfig T (noiseConfig ξ ω))
  have hc : (inferInstance : MeasurableSpace (RegionalConfig S × RegionalConfig T)).comap coord =
      noiseSigma ξ S ⊔ noiseSigma ξ T := by
    change (MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd inferInstance).comap coord = _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
      noiseSigma_comap, noiseSigma_comap]
    rfl
  rw [← hc] at hf
  obtain ⟨g, hg, he⟩ := hf.exists_eq_measurable_comp
  exact ⟨g, hg, fun ω => congrFun he ω⟩

end KPZ.IntervalLocal
