module

public import KPZ.Defs.Products
public import KPZ.Defs.Noise

/-!
# Masses and sampled paths with a path factor

Used for Definition 8.1 and the remarks after it, Lemma 8.5 (the insertion), and Step 2 of the
proof of Lemma 9.10 (an indicator inserted in a mass).

A mass with a nonnegative measurable path factor `G` is wanted, for

* the restricted mass `M^I_{ω,B}` (Section 8.2): `G` is the indicator of the paths in
  `B` throughout `I ∩ [s,t]`;
* the insertion of `exp(-½|X_r - q|²)` in both masses of a removal (Lemma 8.5);
* an indicator of the end position inserted in a mass (Step 2 of the proof of Lemma 9.10);
* "The mixture of bridges may be replaced by any law on Hölder paths" (Section 8.2): a
  law with a density `G` with respect to a mixture of bridges.

`pathMass … ν G` is `∫ E^{x,y}_{s,t}[G(X) 𝒲_{I ∩ [s,t]}(X)] ν(dx, dy)`, and `pathSampledLaw` the
joint law of the sample point and the path drawn from `G 𝒲 P^{x,y}_{s,t} ν` normalised.
`mass` and `restrictedMass` are the cases `G = 1` and `G = 1_{paths in B}`
(`mass_eq_pathMass`, `restrictedMass_eq_pathMass`), and `sampledLaw` is `pathSampledLaw` with
`G = 1` (`sampledLaw_eq_pathSampledLaw`). The factor `G` is deterministic; the endpoint law `ν`
may be random, as in `mass`.

`lawMass … μ` is the mass of an arbitrary law `μ` on paths, `∫ 𝒲_{I ∩ [s,t]}(X) μ(dX)`
("The mixture of bridges may be replaced by any law on Hölder paths", Section 8.2);
Lemma 8.2 (first part) and Lemma 8.4 (inverse moments) are stated for it.
`pathMass_const_eq_lawMass` identifies a mass with a path factor
and a deterministic endpoint law with the mass of the law `G · (bridges mixed by ν₀)`.

Two statements extend `Foundations.Measurability` and `MassMeanOne` to a factor:
`PathMassMeasurability` and `PathMassMean`.

**Noise.** All statements of this file assume a regular white noise (`IsRegularWhiteNoise`), not
only `IsWhiteNoise`: the endpoint laws `ν` are random, and
for a white noise that is only jointly measurable the mass of a random endpoint law depends on the
version of the noise (see the docstring of `IsRegularWhiteNoise`). Every white
noise has a regular version (`Foundations.RegularVersion`), so nothing is lost.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The mass with a path factor `G`,
`M^I_{ω,G} = ∫ E^{x,y}_{s,t}[G(X) 𝒲_{I ∩ [s,t]}(X)] ω(dx, dy)`, in `[0, ∞]`.

Definition 8.1 with a factor `G`, used in Section 8.2 and Lemma 8.5.
`G = 1` is `mass` and `G = 1_{paths in B on I ∩ [s,t]}` is `restrictedMass`. -/
def pathMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (ν : Kernel Ω (Plane × Plane))
    (G : Path → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)
    ∂bridge s t z.1 z.2 ∂ν ω

/-- The joint law of the sample point and the path sampled with a path factor `G`: given `ω`, the
path has law `(M^I_{ω,G})⁻¹ G(X) 𝒲_{I ∩ [s,t]}(X) P^{x,y}_{s,t}(dX) ω(dx, dy)`.

Definition 8.1 with a factor `G`. `G = 1` is `sampledLaw`.
For the probability-law interpretation the mass is required to lie in `(0, ∞)` almost surely,
as in Section 8.2. If the mass is zero, the density is zero almost everywhere on that
fiber under measurability. If the mass is infinite, the density is zero there by `⊤⁻¹ = 0`. -/
def pathSampledLaw (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (G : Path → ℝ≥0∞) : Measure (Ω × Path) :=
  (P ⊗ₘ (bridgeKernel s t ∘ₖ ν)).withDensity fun p =>
    (pathMass η d v ξ I s t ν G p.1)⁻¹ *
      (G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1))

/-- The mass `∫ 𝒲_{I ∩ [s,t]}(X) μ(dX)` of an arbitrary law `μ` on paths, in `[0, ∞]`.

Section 8.2: "The mixture of bridges may be replaced by any law on Hölder paths". For
`μ = G · (bridges mixed by ν₀)` it is `pathMass` (`pathMass_const_eq_lawMass`). -/
def lawMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (μ : Measure Path) (ω : Ω) :
    ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂μ

variable {η d v}

/-- A mass with a path factor `G` and a deterministic endpoint law `ν₀` is the mass of the law
`G · (bridges mixed by ν₀)` on paths, at every sample point where the weight is measurable in the
path.

The two hypotheses are supplied by `Foundations.Measurability` (`bridgeKernel s t (x, y) =
bridge s t x y`) and by the joint measurability of a white noise. Used to apply the statements
for `lawMass` (`ConcavityTails.partMax`, `Moments.partInverse`) to masses with a path factor, as
in Step 1 of the proof of Lemma 8.4 and Steps 3 and 4 of the proof of Lemma 8.5. -/
theorem pathMass_const_eq_lawMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν₀ : Measure (Plane × Plane)) (G : Path → ℝ≥0∞) (ω : Ω)
    (hb : ∀ z : Plane × Plane, bridgeKernel s t z = bridge s t z.1 z.2) (hG : Measurable G)
    (hW : Measurable fun X => weight η d v ξ (I ∩ Set.Icc s t) X ω) :
    pathMass η d v ξ I s t (Kernel.const Ω ν₀) G ω =
      lawMass η d v ξ I s t ((bridgeKernel s t ∘ₘ ν₀).withDensity G) ω := by
  have hW' : Measurable fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) :=
    ENNReal.measurable_ofReal.comp hW
  rw [lawMass, lintegral_withDensity_eq_lintegral_mul _ hG hW',
    Measure.lintegral_bind (bridgeKernel s t).measurable.aemeasurable
      (hG.mul hW').aemeasurable]
  simp only [pathMass, Kernel.const_apply, hb, Pi.mul_apply]

/-- The mass is the mass with factor `1`. -/
theorem mass_eq_pathMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) : mass η d v ξ I s t ν = pathMass η d v ξ I s t ν 1 := by
  funext ω
  simp [mass, pathMass]

/-- The sampled law is the sampled law with factor `1`. -/
theorem sampledLaw_eq_pathSampledLaw (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ)
    (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) :
    sampledLaw η d v P ξ I s t ν = pathSampledLaw η d v P ξ I s t ν 1 := by
  simp [sampledLaw, pathSampledLaw, ← mass_eq_pathMass]

/-- **Measurability with a path factor.** For a measurable `G : Path → [0, ∞]` and a Markov kernel
of endpoint laws, the mass with factor `G` is measurable in the sample point; if it is positive and
finite almost surely, the sampled law with factor `G` is a probability measure whose first
marginal is `P`, and it is `P ⊗ K` for a Markov kernel `K` that is almost surely the normalised
reweighted path law (the fiber law used in Steps 1 and 2 of the proof of Lemma 8.5).

Section 8.2: "For random laws we require positive finite mass almost surely, so
normalisation again gives a measurable probability kernel", applied to the masses with a factor of
Section 8.2 and Lemma 8.5. Extends `Foundations.Measurability` (`G = 1` and indicators). -/
def PathMassMeasurability.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s < t → ∀ I : Set ℝ, MeasurableSet I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      Measurable (pathMass η d v ξ I s t ν G) ∧
      ((∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
        IsProbabilityMeasure (pathSampledLaw η d v P ξ I s t ν G) ∧
        (pathSampledLaw η d v P ξ I s t ν G).map Prod.fst = P ∧
        ∃ K : Kernel Ω Path, IsMarkovKernel K ∧
          (∀ᵐ ω ∂P, K ω = ((bridgeKernel s t ∘ₖ ν) ω).withDensity (fun X =>
            (pathMass η d v ξ I s t ν G ω)⁻¹ *
              (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)))) ∧
          pathSampledLaw η d v P ξ I s t ν G = P ⊗ₘ K)

/-- **The mean of a mass with a path factor.** For a deterministic endpoint law `ν₀` and a
measurable `G ≥ 0`, `E[M^I_{ν₀,G}] = ∫ E^{x,y}_{s,t}[G] ν₀(dx, dy)` (the mass of the free paths).

Section 8.2: "For deterministic laws the mass is positive with mean one", with a factor:
by Tonelli and `E[𝒲_I(X)] = 1` (`Foundations.Moments`, `n = 1`). Extends `Foundations.MassMeanOne`
(`G = 1`). -/
def PathMassMean.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s < t → ∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I →
    ∀ ν₀ : Measure (Plane × Plane), IsProbabilityMeasure ν₀ →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      (∫⁻ ω, pathMass η d v ξ I s t (Kernel.const Ω ν₀) G ω ∂P) =
        ∫⁻ z, ∫⁻ X, G X ∂bridge s t z.1 z.2 ∂ν₀

/-- **Integrals against the sampled law with a path factor.** If the mass with factor `G` is
almost surely positive and finite, then for every measurable `F ≥ 0` on `Ω × Path`
`∫ M_{ω,G} F dP_{*,G} = E[∫ F(ω, X) G(X) 𝒲(X) (P^{x,y}_{s,t} ν_ω)(dX)]`.

For `G = 1` it is the same identity for `sampledLaw` (`sampledLaw_eq_pathSampledLaw`). It is the
disintegration of the sampled law against the mass-weighted reference measure; (8.11) and (8.13)
follow from it. -/
def PathSampledLawIntegral.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s < t → ∀ I : Set ℝ, MeasurableSet I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      (∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
    ∀ F : Ω × Path → ℝ≥0∞, Measurable F →
      (∫⁻ p, pathMass η d v ξ I s t ν G p.1 * F p ∂pathSampledLaw η d v P ξ I s t ν G) =
        ∫⁻ ω, ∫⁻ X, F (ω, X) * (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω))
          ∂((bridgeKernel s t ∘ₖ ν) ω) ∂P

end KPZ
