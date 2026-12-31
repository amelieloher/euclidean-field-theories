module

public import KPZ.Defs.Noise
public import KPZ.Defs.Bridge
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weights, kernels, masses, sampled paths and two-ended heights

Definition 8.1.

Parameters: the mollifier `η`, the cutoff `d`, the strength `v`, the side `l` (the type of the
noise), and a noise process `ξ` on a measurable space `Ω` (a white noise in all theorems).

Masses and kernels are `ℝ≥0∞`-valued Lebesgue integrals of positive weights, so they are defined
at every sample point without integrability conditions. Deterministic probability laws have
positive finite mass almost surely under a white noise (`Foundations.MassMeanOne`); for random laws
the statements assume positive finite mass almost surely (Section 8.2) and a regular
white noise (`IsRegularWhiteNoise`). The logarithm of a mass that can vanish (a restricted mass)
is taken in `EReal` (`ENNReal.log`, `log 0 = ⊥`), never with `Real.log`.
The paper's endpoint law `ω` (a probability measure on `ℝ² × ℝ²`, possibly random) is a kernel
`ν : Kernel Ω (ℝ² × ℝ²)` here, because `ω` denotes the sample point; a deterministic law `ν₀` is
`Kernel.const Ω ν₀`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- An active set: a finite union of bounded intervals.

Section 8.2: "An *active set* is a finite union `I` of bounded intervals." (An interval of
`ℝ` is an order-connected set.) The definitions below accept any `I : Set ℝ`; the statements say
which `I` they allow. -/
def IsActiveSet (I : Set ℝ) : Prop :=
  ∃ J : Finset (Set ℝ), (∀ K ∈ J, K.OrdConnected ∧ Bornology.IsBounded K) ∧
    I = ⋃₀ (J : Set (Set ℝ))

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The weight `𝒲_I(X) = exp(∫_I W(dr, X_r) - ½ w(0) |I|)` of a path, with
`∫_I W(dr, X_r) = ξ(f_X)`.

Section 8.2, (8.2). Here `w(0) = v ρ_d(0)` is the unperiodised potential at `0`
and `|I|` the Lebesgue measure of `I` (Lean's `toReal` gives `0` if `|I| = ∞`; `I` is bounded in
every use). -/
def weight (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (X : Path) (ω : Ω) : ℝ :=
  Real.exp (ξ (pathProfile η d v l I X) ω - pairPotential η d v 0 * (volume I).toReal / 2)

/-- The kernel `Π^I_{s,t}(x,y) = p_{t-s}(y-x) E^{x,y}_{s,t}[𝒲_{I ∩ [s,t]}(X)]`, in `[0, ∞]`.

Section 8.2, (8.3). This is the density of the operator for positive durations
`s < t`. At zero duration the operator is the identity (Section 8.2), represented by the
Dirac transition; it has no density and is handled where it occurs (`pointHeight`). -/
def transitionKernel (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (t - s) (y - x)) *
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t x y

/-- The mass `M^I_ω = ∫ E^{x,y}_{s,t}[𝒲_{I ∩ [s,t]}(X)] ω(dx, dy)` of an endpoint law on
`[s, t]` with active set `I`, in `[0, ∞]`.

Definition 8.1. The endpoint law `ω` of the paper is `ν ω`
(random laws: Section 8.2, Section 8.5; for a random law with an atom at an end of the active
set the mass depends on the version of `ξ` unless `ξ` is regular, see `IsRegularWhiteNoise`). -/
def mass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (ν : Kernel Ω (Plane × Plane))
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t z.1 z.2 ∂ν ω

/-- The restricted mass `M^I_{ω,B}`: the mass of the paths that stay in `B` throughout
`I ∩ [s, t]`.

Section 8.2: "For closed `B ⊆ ℝ²`, `M^I_{ω,B}` restricts the mass to paths in `B`
throughout `I ∩ [s,t]`." -/
def restrictedMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (B : Set Plane) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ X, {X : Path | ∀ r ∈ I ∩ Set.Icc s t, X r ∈ B}.indicator
    (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) X ∂bridge s t z.1 z.2 ∂ν ω

/-- The mass restricted to a moving tube: the mass of the paths with `X_r ∈ B_r` for every
`r ∈ I ∩ [s, t]`. A constant tube `B_r = B` gives `restrictedMass` (`tubeMass_const`).

Step 4 of the proof of Lemma 9.10: "restrict each test before truncation to paths staying within
`R/4` of its moving centre"; Section 8.2 for a fixed `B`. -/
def tubeMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (B : ℝ → Set Plane) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ X, {X : Path | ∀ r ∈ I ∩ Set.Icc s t, X r ∈ B r}.indicator
    (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) X ∂bridge s t z.1 z.2 ∂ν ω

/-- The joint law `P_*` of the noise (and of the endpoint law, if random) and the sampled path:
given the sample point `ω`, the path has law
`(M^I_ω)⁻¹ 𝒲_{I ∩ [s,t]}(X) P^{x,y}_{s,t}(dX) ω(dx, dy)`.

Definition 8.1. It is a measure on `Ω × Path`; its first
marginal is `P` and it is a probability measure when the mass is positive and finite
`P`-almost surely (`Foundations.Measurability`). On the null set where the mass is infinite,
`(M^I_ω)⁻¹ = 0` in `ℝ≥0∞`. -/
def sampledLaw (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) : Measure (Ω × Path) :=
  (P ⊗ₘ (bridgeKernel s t ∘ₖ ν)).withDensity fun p =>
    (mass η d v ξ I s t ν p.1)⁻¹ * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1)

/-- The two-ended mass `e^{𝔉^l_{s,t}(x,y)} = M^{[s+1,t-1]}_ω` for `ω = δ_{(x,y)}`, in `[0, ∞]`.

Definition 8.1. Its sampled path is
`sampledLaw P ξ (Set.Icc (s+1) (t-1)) s t (Kernel.const Ω (Measure.dirac (x, y)))`. -/
def twoEndedMass (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω

/-- The two-ended height `𝔉^l_{s,t}(x,y) = log M^{[s+1,t-1]}_{δ_{(x,y)}}`, and `0` for
all `(x, y)` at a sample point where the mass is infinite somewhere. So it is continuous in `(x, y)`
at every sample point.

Definition 8.1; Section 8.3: "Positivity and mean one of
the mass give finiteness on a countable dense set, hence everywhere by convexity, and we use this
continuous version." The version is explicit: at a sample point where the two-ended mass is finite
at every `(x, y)`, the height is `log` of the mass; on the remaining null event the whole field is
`0`. Continuity for every sample point, convexity (8.7) and the full probability of the
event are `Foundations.TwoEndedConvex`; `p_{t-s}(y-x)` times the two-ended mass is the density of
`P_1 Π P_1` at every sample point (`Foundations.TwoEndedForms`), and the exponential of the real
height represents that mass almost surely. `𝔉_{s,t} = 𝔉^∞_{s,t}` and `𝔉_t = 𝔉_{0,t}(0,0)`. -/
def twoEndedHeight (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  open Classical in
  if ∀ x' y', twoEndedMass η d v ξ s t x' y' ω ≠ ⊤ then
    Real.log (twoEndedMass η d v ξ s t x y ω).toReal
  else 0

end KPZ
