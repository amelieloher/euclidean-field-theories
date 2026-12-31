module

public import KPZ.Statements.PathMass

/-!
# Foundations: joint law of noise and sampled path

* `SampledNoiseLaw`: for a deterministic endpoint law, the joint law of the noise configuration
  and of the sampled path is the same for all white noises (Section 8.3, Step 3 of the proof of
  Lemma 9.11).

The freezing lemma used with it (in the proofs of Lemmas 8.12, 9.16 and 9.23 and in Step 1 of the
proof of Proposition 9.17) is `KPZ.Foundations.Freezing.Stmt` of
`Foundations/GeneralProbability.lean`; a σ-field `𝒞` is its variable
`Y = id : (Ω, mΩ) → (Ω, 𝒞)`.

The noise configuration of `ξ` at `ω` is `fun h => ξ h ω : NoiseSpace l → ℝ`, with the product
σ-algebra; `noiseSigma ξ Set.univ` is the comap of this map. Laws of configurations do not depend
on the version of the noise; this is why the statement is phrased with configurations.

**Noise.** `SampledNoiseLaw` keeps `IsWhiteNoise`: with a deterministic endpoint law
the sampled law does not depend on the version of the noise, so the statement is stronger as it is,
and the regular noises of Sections 8 and 9 are white noises.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The joint law of the noise and the sampled path depends only on the law of the noise.** For
a deterministic endpoint law `ν`, a measurable path factor `G` and any two white noises `ξ` (under
`P`) and `ξ'` (under `P'`), the image of the sampled law `pathSampledLaw` under
`(ω, X) ↦ (configuration of the noise at ω, X)` is the same.

Section 8.3 ("For deterministic `ω` each transformation also preserves the joint law
of the noise and the sampled path") and Step 3 of the proof of Lemma 9.11 ("Reversing the noise and
path preserves their joint law") use this. With `MassTransform` (image noise, every sample point)
and `MapNoise` it gives these invariances. `G = 1` is `sampledLaw`
(`sampledLaw_eq_pathSampledLaw`); the factor `G` lets the statement compose with `MassTransform`,
which carries a factor. -/
def SampledNoiseLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 0 < l →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ' : NoiseSpace l → Ω' → ℝ), IsWhiteNoise l ξ' P' →
  ∀ I : Set ℝ, MeasurableSet I → ∀ s t : ℝ, s < t →
  ∀ ν : Measure (Plane × Plane), IsProbabilityMeasure ν →
  ∀ G : Path → ℝ≥0∞, Measurable G →
    (pathSampledLaw η d v P ξ I s t (Kernel.const Ω ν) G).map
        (fun p : Ω × Path => ((fun h => ξ h p.1), p.2)) =
      (pathSampledLaw η d v P' ξ' I s t (Kernel.const Ω' ν) G).map
        (fun p : Ω' × Path => ((fun h => ξ' h p.1), p.2))

end KPZ.Foundations
