module

public import KPZ.Defs.Products

/-!
# Foundations: weights, kernels and masses

Background statements about the objects of Definition 8.1:
measurability, masses of deterministic laws, the semigroup property, locality and monotonicity.
The statements about sampled paths with a path factor are in `Statements/PathMass.lean`
(`PathMassMeasurability`, `PathMassMean`, `PathSampledLawIntegral`); together with `Measurability`
they cover the measurability and normalisation of Section 8.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Measurability.** The bridges depend measurably on the end points (the kernel `bridgeKernel`
takes the value `bridge s t x y` at `(x, y)`); the weight is jointly measurable in the path and the
sample point; the kernel `Π^I_{s,t}(x,y)` is jointly measurable in `(x, y, ω)`; masses and masses
restricted to tubes of closed sets (in particular `restrictedMass`, closed `B`) of deterministic
end point laws are measurable.

Section 8.2: "measurably in `x, y`". For random end point laws and sampled laws see
`PathMassMeasurability` (regular noise). The path sets
`{X | ∀ r ∈ I ∩ [s,t], X r ∈ B r}` are closed (`isClosed_setOf_mem_tube`). -/
def Measurability.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ s t : ℝ, s < t →
      (∀ x y : Plane, bridgeKernel s t (x, y) = bridge s t x y) ∧
      ∀ I : Set ℝ, MeasurableSet I →
        (Bornology.IsBounded I →
          Measurable fun p : Path × Ω => weight η d v ξ I p.1 p.2) ∧
        Measurable (fun p : (Plane × Plane) × Ω =>
          transitionKernel η d v ξ I s t p.1.1 p.1.2 p.2) ∧
        ∀ ν₀ : Measure (Plane × Plane), IsProbabilityMeasure ν₀ →
          Measurable (mass η d v ξ I s t (Kernel.const Ω ν₀)) ∧
          ∀ B : ℝ → Set Plane, (∀ r, IsClosed (B r)) →
            Measurable (tubeMass η d v ξ I s t (Kernel.const Ω ν₀) B)

/-- **Masses of deterministic laws.** For a deterministic end point law, the mass is positive at
every sample point and has mean one.

Section 8.2: "For deterministic laws the mass is positive with mean one." -/
def MassMeanOne.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ I : Set ℝ, MeasurableSet I → ∀ s t : ℝ, s < t →
    ∀ ν₀ : Measure (Plane × Plane), IsProbabilityMeasure ν₀ →
      (∀ ω, 0 < mass η d v ξ I s t (Kernel.const Ω ν₀) ω) ∧
      ∫⁻ ω, mass η d v ξ I s t (Kernel.const Ω ν₀) ω ∂P = 1

/-- **Chapman–Kolmogorov.** For `s < r < t` and fixed `(x, y)`, almost surely
`Π^I_{s,t}(x,y) = ∫ Π^I_{s,r}(x,z) Π^I_{r,t}(z,y) dz`.

Section 8.2: "Since the weight factors, `Π^I_{s,t} = Π^I_{s,r}Π^I_{r,t}` almost surely as
integral operators." For fixed `(x, y)` it holds for every white noise (the law of `z` has a
density). At random points (an end point law `ν` depending on `ω`) it follows for a regular noise
from `AdditivityAlongBridges` and `BridgeSplit`. -/
def ChapmanKolmogorov.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ I : Set ℝ, MeasurableSet I → ∀ s r t : ℝ, s < r → r < t → ∀ x y : Plane,
      ∀ᵐ ω ∂P, transitionKernel η d v ξ I s t x y ω =
        ∫⁻ z, transitionKernel η d v ξ I s r x z ω * transitionKernel η d v ξ I r t z y ω

/-- **Locality, for every end point law.** For a regular white noise and a tube `(B_r)` of closed
sets, there is a function `g` of the end points and of the noise during `I ∩ [s,t]` within
distance `d/8` of the tube modulo `l` (measurable for the product of the Borel σ-algebra and that
σ-algebra) such that for EVERY Markov kernel `ν` of end point laws (which may depend on all of the
noise) the mass restricted to the tube is `∫ g(z, ·) ν(dz)` almost surely. A closed `B` is the
constant tube (`tubeMass_const`); `B = ℝ²` gives the plain mass.

Section 8.2: "Since `η_d ≥ 0` is supported in `B_{d/8}`, for fixed `ω` this mass ... uses
only the noise at these times within distance `d/8` of `B` modulo `l`". Random end point laws are
used in Section 8.5, Step 1 of the proof of Lemma 9.10 and Lemma 9.22; moving tubes in Step 4 of
the proof of Lemma 9.10. No measurability of the tube in time is needed. Proof: a regular version
of the noise of the region, built from an orthonormal basis of the functions vanishing off the
region, agrees with `ξ` along the smooth families `(x, y) ↦ f_{X(x,y,b)}` of `PathProfile` for all
`(x, y)` at once, for each centred bridge `b`; then Tonelli as in `AdditivityAlongBridges`. -/
def Locality.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ I : Set ℝ, MeasurableSet I → ∀ s t : ℝ, s < t →
    ∀ B : ℝ → Set Plane, (∀ r, IsClosed (B r)) →
      ∃ g : (Plane × Plane) × Ω → ℝ≥0∞,
        Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
          (noiseSigma ξ {p : ℝ × Plane | p.1 ∈ I ∩ Set.Icc s t ∧
            ∃ b ∈ B p.1, torusNorm l (p.2 - b) ≤ d / 8})] g ∧
        ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
          tubeMass η d v ξ I s t ν B =ᵐ[P] fun ω => ∫⁻ z, g (z, ω) ∂ν ω

/-- **Monotonicity in the noise.** Shifting the noise by a nonnegative `f ∈ L²(ℝ × 𝕋_l)` decreases
neither the weight of a path nor any restricted mass, at any sample point.

Section 8.2: "Nonnegative shifts of `ξ` increase the weight since `η ≥ 0`"; Section 8.2: "for
fixed `ω` this mass is nondecreasing in `ξ`". It holds for every noise process (proved in
`Sanity.lean`, `monotonicity`). -/
def Monotonicity.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) (f : NoiseSpace l),
      0 ≤ᵐ[spaceTimeMeasure l] f →
    ∀ (I : Set ℝ) (ω : Ω),
      (∀ X : Path, weight η d v ξ I X ω ≤ weight η d v (shiftNoise ξ f) I X ω) ∧
      ∀ (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) (B : Set Plane),
        restrictedMass η d v ξ I s t ν B ω ≤ restrictedMass η d v (shiftNoise ξ f) I s t ν B ω

end KPZ.Foundations
