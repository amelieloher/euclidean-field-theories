module

public import KPZ.Statements.Window
public import KPZ.Statements.PathMass
public import Mathlib.Probability.Independence.Basic

/-!
# Lemma 8.5 and the change of law (8.11)

The setting is in Section 8.5, together with (8.11).

Split into three statements, used separately:
* `Removal.partChange` — (8.11), `P̄_*[𝒜] = E_*[Ξ 1_𝒜]` (no window; used in the proof and in
  Step 5 of the proof of Lemma 9.10);
* `Removal.partRatio` — (8.12), conditionally on `𝓗_J`, with the optional insertion
  `exp(-½|X_r - q|²)` (used in Lemmas 8.6, 8.7 and 9.10 and in Sections 9.4, 10 and 11);
* `Removal.partEvents` — comparison of event probabilities after `k` removals.

Setting (Section 8.5): `ω` is a random endpoint law, here a Markov kernel `ν` from the
sample space; `J = [a, b] ⊆ [s, t]` with `0 < |J| ≤ 4`; `𝓗_J` is the σ-field of `ω` and of the
noise off `J` (time slab `J × 𝕋_l`), independent of the noise on `J`; the middle half is
`J₀ = [a + |J|/4, b - |J|/4]`; the ratio is `Ξ = M^I_ω / M^{I \ J₀}_ω`.

Stated in `KPZ/Statements/Foundations/StationaryRemoval.lean`: the removal at a stationary start
(Step 5 of the proof of Lemma 8.5), which needs the stationary law `μ` and (8.4) on
the torus (Proposition 5.1). Not stated: the comparison of probabilities after several removals
of which one is at a stationary start. Step 5 shows that the ratio at a stationary start is the
ratio of a removal of the middle half of
`[-t₀/2, 3t₀/2]` for a random endpoint law `ω ∝ p_{t+b+t₀/2}(y - x) e^{H_{-t₀/2}(x)} dx δ_y`, which
`partRatio` covers.

Added: `Removal.massAfter` — if the mass before a removal is almost surely
positive and finite, so is the mass after it. `partChange` and `partRatio` keep the hypothesis on
the masses after the removal; with `massAfter` it follows from the one before.

All statements assume a regular white noise (`IsRegularWhiteNoise`): the endpoint law `ν` is
random, and for a white noise that is only jointly measurable (8.11) fails (see the docstring of
`IsRegularWhiteNoise`: a version that changes the mass of the paths from a random point but not the
mass after the removal). Every white noise has a regular version (`Foundations.RegularVersion`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The middle half `[a + (b-a)/4, b - (b-a)/4]` of `[a, b]` (Section 8.5). -/
def middleHalf (a b : ℝ) : Set ℝ := Set.Icc (a + (b - a) / 4) (b - (b - a) / 4)

/-- **The change of law (8.11)** (Section 8.5), for one removal.

"For an event `𝒜` determined by the sampled path, `ω` and the retained noise,
`P̄_*[𝒜] = E_*[Ξ 1_𝒜]`."

Form: `P_*` and `P̄_*` are the sampled laws with active sets `I` and `I \ J₀` (with a deterministic
path factor `G`, `PathMass.lean`); "determined by the sampled path, `ω` and the retained noise" is:
almost everywhere equal, for the reference measure `P ⊗ (bridges mixed by ν)`, to a set measurable
for (σ(ω) ∨ noise off `J₀`) ⊗ (paths). No window is needed. The hypotheses are those of the setting
(Section 8.5). -/
def Removal.partChange.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
          noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ))
        (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      (∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
      (∀ᵐ ω ∂P, pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ 0 ∧
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ ⊤) →
    ∀ A A' : Set (Ω × Path),
      MeasurableSet[(MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
          noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)).prod inferInstance] A' →
      A =ᵐ[P ⊗ₘ (bridgeKernel s t ∘ₖ ν)] A' →
      pathSampledLaw η d v P ξ (I \ middleHalf a b) s t ν G A =
        ∫⁻ p in A, pathMass η d v ξ I s t ν G p.1 /
          pathMass η d v ξ (I \ middleHalf a b) s t ν G p.1 ∂pathSampledLaw η d v P ξ I s t ν G

/-- **Masses after a removal.**

In the setting of Section 8.5 (`σ(ω) ∨ noise off J` independent of the noise on `J`),
if the mass before the removal of the middle half `J₀` of `J = [a, b]` is almost surely positive and
finite, so is the mass after it. This is the hypothesis "the masses below are positive and finite"
(Section 8.5) for the second mass, derived from the first; the uses with random endpoint laws
(Step 1 of the proof of Lemma 9.10, Step 2 of the proof of Proposition 10.5) need it.
No window and no bound on `|J|` are needed. -/
def Removal.massAfter.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t →
      Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
          noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ))
        (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      (∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
      ∀ᵐ ω ∂P, pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ 0 ∧
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ ⊤

/-- **Lemma 8.5, the ratio.**

"Let `(d,v) ∈ 𝔉(C₀)`, `l ∈ [8,∞]` and `0 < p < ∞`. The ratio of every removal satisfies
`E[Ξ²] + E[Ξ^{-p}] ≤ C(p)`, and for the removal of the middle half of `J` the same bound holds
conditionally on `𝓗_J`. … The bounds on `Ξ` also hold, uniformly in `q ∈ ℝ²`, if the factor
`exp(-½|X_r - q|²)` is inserted in both masses at one time `r` that is the midpoint of `J` or lies
off the interior of `J`."

Differences of form:
* Conditional on `𝓗`: `∫_B (Ξ² + Ξ^{-p}) dP ≤ C(p) P(B)` for every `𝓗`-measurable `B`, which is
  `E[Ξ² + Ξ^{-p} | 𝓗] ≤ C(p)` a.s. without conditional expectations of `[0,∞]`-valued variables.
  `B = Ω` is the unconditional bound. `𝓗` is any σ-algebra containing `σ(ω)` and the noise off `J`
  and independent of the noise on `J`; `𝓗_J` is the smallest. (The bound for a larger `𝓗` follows
  from the one for `𝓗_J`, since `Ξ` is a function of `𝓗_J` and of the noise on `J`.)
* "every removal": a removal "in the product left by previous ones" is a removal with the active
  set left by them, so an arbitrary bounded measurable active set `I` covers it.
* The factor `G` is `1` or the insertion, at a time `r` with `r = (a+b)/2` or `r ∉ (a, b)`.
* "Suppose that the masses below are positive and finite" (Section 8.5): both masses are almost
  surely in `(0, ∞)`; the second follows from the first by `Removal.massAfter`.
* `C` depends on `C₀`, `η`, `p`, and is chosen before everything else. Moments are lower Lebesgue
  integrals of `[0,∞]`-valued variables. -/
def Removal.partRatio.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
    ∀ 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}, Measurable[𝓗.1] (fun ω => ν ω) →
      noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ) ≤ 𝓗.1 →
      Indep 𝓗.1 (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P →
    ∀ G : Path → ℝ≥0∞, (G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = (a + b) / 2 ∨ r ∉ Set.Ioo a b) ∧
        G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) →
      (∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
      (∀ᵐ ω ∂P, pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ 0 ∧
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ ⊤) →
    ∀ B : Set Ω, MeasurableSet[𝓗.1] B →
      (∫⁻ ω in B, ((pathMass η d v ξ I s t ν G ω /
            pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (2 : ℝ) +
          (pathMass η d v ξ I s t ν G ω /
            pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (-p)) ∂P) ≤
        ENNReal.ofReal C * P B

/-- **Lemma 8.5, event probabilities.**

"If `P̄_*` arises from `P_*` by `k` successive removals and the event `𝒜` is determined by the
sampled path, `ω` and the retained noise, then `P̄_*[𝒜] ≤ C(k) P_*[𝒜]^{2^{-k}}`,
`P_*[𝒜] ≤ C(k) P̄_*[𝒜]^{2^{-k}}`."

Form: the `k` removals are the middle halves of `J_i = [a_i, b_i] ⊆ [s,t]`, `0 < |J_i| ≤ 4`,
removed in the order `i = 0, …, k-1`; after `m` removals the active set is
`I \ ⋃_{i<m} J_{i,0}`. For each removal `σ(ω) ∨ (noise off J_i)` is independent of the noise on
`J_i`, and all the masses are almost surely in `(0, ∞)` (Section 8.5). The retained noise
is the noise off `⋃_i J_{i,0}`; "determined by" is as in `partChange`. `C` depends on `C₀`,
`η`, `k`. The insertion is not part of this clause of the paper. -/
def Removal.partEvents.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : Fin k → ℝ, (∀ i, s ≤ a i ∧ a i < b i ∧ b i ≤ t ∧ b i - a i ≤ 4) →
      (∀ i, Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
          noiseSigma ξ ((Set.Icc (a i) (b i))ᶜ ×ˢ Set.univ))
        (noiseSigma ξ (Set.Icc (a i) (b i) ×ˢ Set.univ)) P) →
      (∀ m : ℕ, m ≤ k → ∀ᵐ ω ∂P,
        mass η d v ξ (I \ ⋃ (i : Fin k) (_ : i.val < m), middleHalf (a i) (b i)) s t ν ω ≠ 0 ∧
        mass η d v ξ (I \ ⋃ (i : Fin k) (_ : i.val < m), middleHalf (a i) (b i)) s t ν ω ≠ ⊤) →
    ∀ A A' : Set (Ω × Path),
      MeasurableSet[(MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
          noiseSigma ξ ((⋃ i, middleHalf (a i) (b i))ᶜ ×ˢ Set.univ)).prod inferInstance] A' →
      A =ᵐ[P ⊗ₘ (bridgeKernel s t ∘ₖ ν)] A' →
      sampledLaw η d v P ξ (I \ ⋃ i, middleHalf (a i) (b i)) s t ν A ≤
          ENNReal.ofReal C * sampledLaw η d v P ξ I s t ν A ^ ((2 : ℝ)⁻¹ ^ k) ∧
        sampledLaw η d v P ξ I s t ν A ≤
          ENNReal.ofReal C * sampledLaw η d v P ξ (I \ ⋃ i, middleHalf (a i) (b i)) s t ν A ^
            ((2 : ℝ)⁻¹ ^ k)

end KPZ
