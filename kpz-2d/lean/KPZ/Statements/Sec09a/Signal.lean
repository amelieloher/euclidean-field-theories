module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# A local test: Lemma 9.10

The setting (Section 9.2): the plane or the torus `𝕋_l` with `l ≥ 8`, lifted to `ℝ²`;
parameters in `𝔉_±(C₀)` (here `TwoSidedWindow Cw d v`); a time `t`; a product (Definition 8.1)
on `[s₀, t₀]` with active set `I ⊇ [t, t+1]` and a possibly random endpoint law
`ν`, such that `ν` and the noise off `[t, t+1]` are jointly independent of `ξ_{[t,t+1]}`; its mass
`𝒵` with `log 𝒵 ∈ L²`; its sampled path `Y`; and the σ-field `𝓗` of `ν` and the noise off
`[t + 1/4, t + 3/4]`.

The period `l` comes before the probability space, since the type `NoiseSpace l → Ω → ℝ` of the
noise depends on it.

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (a random
endpoint law `ν` and the removal of the noise on a middle interval), and only for a regular noise do
such evaluations not depend on the version of the noise. Nothing is lost: every white noise has a
regular version with the same finite-dimensional laws (`Foundations.RegularVersion`), and the
laws of the heights are the same for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.10** (A local test), with the setting of Section 9.2.

"For `C₀ ≥ 1` there are `C, c > 0`, depending on `C₀` and `η`, with the following property. For
parameters in `𝔉_±(C₀)` there are functions `f_{x,ẋ} ∈ [0, C]` of `ξ_{[t+1/4, t+3/4]}`,
`(x, ẋ) ∈ ℤ² × ℤ²`, such that for every product as above and every finite `𝓗`-measurable set `𝒦`
of indices with at most `n₁` positions `x`, at mutual distance at least one modulo `lℤ²` on the
torus, and `n₂` velocities `ẋ`, the sum `X = ∑_𝒦 (f_{x,ẋ} - E[f_{x,ẋ}])` satisfies
`E[X | 𝓗] = 0`, `E[X² | 𝓗] ≤ C n₁ n₂²`, `E[X log 𝒵] ≥ c P_*[ℳ_𝒦]⁴`, where `ℳ_𝒦` is the event
that `|(3Y_{t+1/4} + Y_{t+3/4})/4 - x| ≤ 1` and `|2(Y_{t+3/4} - Y_{t+1/4}) - ẋ| ≤ 1` for some
`(x, ẋ) ∈ 𝒦`."

Lean form.
* The period `l ∈ [8, ∞]` (`l = ⊤` is the plane) comes before `Ω`; see the module docstring.
* The product: an active set `I`, times `s₀ < t₀`, and a Markov kernel `ν` (the endpoint law
  `ω` of Definition 8.1, a probability measure, random through `Ω`). "Noise active throughout
  `[t, t+1]`" is `[t, t+1] ⊆ I ∩ [s₀, t₀]`.
* Joint independence is `Indep (σ(ν) ⊔ σ(ξ off [t, t+1])) σ(ξ on [t, t+1])`; the noise "on a time
  interval `J`" is `noiseSigma ξ (timeSlab J)`, and the noise off `J` is the same for the
  complement.
* `log 𝒵 ∈ L²` is stated for `log 𝒵.toReal` together with `0 < 𝒵 < ∞` almost surely
  (Section 8.2: "For random laws we require positive finite mass almost surely").
* The `f_i` are `noiseSigma`-measurable functions with values in `[0, C]` (exact measurability).
  They are chosen before the product and before `𝒦`.
* `𝒦 : Ω → Finset (ℤ² × ℤ²)` is `𝓗`-measurable up to null sets (`IsRandomFinsetIn`). Positions
  are `latticePoint x`; "mutual distance at least one modulo `lℤ²`" is
  `1 ≤ torusNorm l (x - x')` for distinct positions (automatic on the plane).
* The conclusion adds the integrability of `X`, `X²` and `X log 𝒵`; `X` is bounded by
  `2C n₁ n₂`, so these are automatic once `X` is measurable.
* `ℳ_𝒦` uses the Euclidean distance of the lifted path to the lattice points, as written. It is
  a subset of `Ω × Path`, measured by `P_* = sampledLaw`; it is measurable up to a `P_*`-null
  set. -/
def LocalTest.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ l : ℝ≥0∞, 8 ≤ l →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ t : ℝ,
  ∃ f : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Ω → ℝ,
    (∀ i, Measurable[noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))] (f i)) ∧
    (∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ C) ∧
    ∀ (I : Set ℝ) (s₀ t₀ : ℝ) (ν : Kernel Ω (Plane × Plane)), IsMarkovKernel ν →
      IsActiveSet I → s₀ < t₀ → Set.Icc t (t + 1) ⊆ I → Set.Icc t (t + 1) ⊆ Set.Icc s₀ t₀ →
      Indep (endpointSigma ν ⊔ noiseSigma ξ (timeSlab t (t + 1))ᶜ)
        (noiseSigma ξ (timeSlab t (t + 1))) P →
      (∀ᵐ ω ∂P, 0 < mass η d v ξ I s₀ t₀ ν ω ∧ mass η d v ξ I s₀ t₀ ν ω < ⊤) →
      MemLp (fun ω => Real.log (mass η d v ξ I s₀ t₀ ν ω).toReal) 2 P →
    ∀ (n₁ n₂ : ℕ) (K : Ω → Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))),
      IsRandomFinsetIn P (endpointSigma ν ⊔ noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ)
        K →
      (∀ ω, ((K ω).image Prod.fst).card ≤ n₁) →
      (∀ ω, ((K ω).image Prod.snd).card ≤ n₂) →
      (∀ ω, ∀ i ∈ K ω, ∀ i' ∈ K ω, i.1 ≠ i'.1 →
        1 ≤ torusNorm l (latticePoint i.1 - latticePoint i'.1)) →
      let X : Ω → ℝ := fun ω => ∑ i ∈ K ω, (f i ω - (∫ ω', f i ω' ∂P))
      let logZ : Ω → ℝ := fun ω => Real.log (mass η d v ξ I s₀ t₀ ν ω).toReal
      let ℳ : Set (Ω × Path) := {p | ∃ i ∈ K p.1,
        ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (t + 1 / 4) + p.2 (t + 3 / 4)) - latticePoint i.1‖ ≤ 1 ∧
        ‖(2 : ℝ) • (p.2 (t + 3 / 4) - p.2 (t + 1 / 4)) - latticePoint i.2‖ ≤ 1}
      Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧ Integrable (fun ω => X ω * logZ ω) P ∧
      condExp (endpointSigma ν ⊔ noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ) P X =ᵐ[P] 0 ∧
      condExp (endpointSigma ν ⊔ noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ) P
        (fun ω => X ω ^ 2) ≤ᵐ[P] (fun _ => C * n₁ * (n₂ : ℝ) ^ 2) ∧
      c * (sampledLaw η d v P ξ I s₀ t₀ ν).real ℳ ^ 4 ≤ (∫ ω, X ω * logZ ω ∂P)

end KPZ
