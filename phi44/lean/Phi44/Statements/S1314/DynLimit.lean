module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Lemma 13.1 (`l.dynlimit`): the dynamics at `λ_c`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Lemma 13.1, the sup bound** (`l.dynlimit`, paper line 4465; the bound is proved at line 4470: "Integrating the equation in
time, we see from (S3) that `𝔼[sup_{t'≤t} φ(t',x)²]` is bounded uniformly in `x`, so the sum in the lemma is finite").

Lean form: for every solution of the critical dynamics and every `t ≥ 0` there is a finite `C` with
`∫⁻ sup_{s∈[0,t]} φ(s,x)² dP ≤ C` for every site `x` (a lower integral of a supremum in `[0,∞]`: no junk value). Added to the
lemma because the proof of Theorem D (integrability of the tested paths) uses it (`ARCH-P1B-REPORT` §3). -/
def CriticalDynamicsSupBound.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ t : ℝ, 0 ≤ t → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ x : Site, ∫⁻ ω, ⨆ s ∈ Set.Icc 0 t, ENNReal.ofReal (φ s ω x ^ 2) ∂P ≤ C

/-- **Lemma 13.1, torus convergence** (`l.dynlimit`, paper line 4465, last sentence; proof lines 4468–4470): "With the same
noise, and initial fields which converge to its initial field locally in `L²`, the stationary solutions on the tuned tori
converge to it locally in `L²`, uniformly for bounded times."

Lean form and differences.
* "the tuned tori": STATED MORE GENERALLY, for every sequence of tori of sides `L_M → ∞` and masses `λ_M → λ_c` whose Gibbs
  measures have uniformly bounded fourth moments (the solutions started from them are the stationary ones). These are the two
  properties that the proof takes from Theorem 9.4 (`λ_M → λ_c`) and from (S3) (moments); the tuned tori have them
  (`Phi44.CriticalPoint.Stmt`, (S3) of Proposition 8.22). The user instantiates with `L_M = Q b^M`,
  `λ_M = tunedMass …`. The moments at positive times, which the proof reads in (e.iterate), follow from those of the Gibbs
  measures by the stationarity of the torus dynamics (`TorusLangevinStationaryReversible.Stmt`, line 4452).
* Tori are identified with the boxes `InTorusBox L` centred at the origin, and "the same noise" is `restrictNoise L ξ`
  (`Phi44.Defs.S1314.TorusDynamics`).
* "converge to its initial field locally in `L²`": `𝔼|ψ_M(x mod L_M) − φ(0,x)|² → 0` for every site `x`; the torus solutions are
  driven by the restricted noise and start from `ψ_M`, independent of the values of the restricted noise on `L²`
  (`IsTorusLangevinSolution`, `noiseLpCoordinates`). If `ψ_M` is independent of the `L²` coordinates of the noise of `ℤ⁴`,
  it is independent of those of the restricted noise (`RestrictNoiseIsWhite.Stmt`), so the hypotheses can be met for every
  solution on `ℤ⁴` (on an extension of its probability space carrying the Skorokhod coupling of line 4469).
* "converge … locally in `L²`, uniformly for bounded times": for every `T` and site `x`,
  `sup_{t∈[0,T]} 𝔼|φ_M(t, x mod L_M) − φ(t,x)|² → 0`.
* Existence, uniqueness and the stationarity and reversibility of the solution on `ℤ⁴` are the statements
  `Phi44.CriticalLangevinExists.Stmt`, `Phi44.CriticalLangevinUnique.Stmt`, `Phi44.CriticalLangevinStationaryReversible.Stmt`
  of Part I; Lemma 13.1 is their conjunction with the two statements of this file (`CriticalDynamicsAtCriticalMass.Stmt`). -/
def CriticalDynamicsTorusLimit.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ (Ls : ℕ → ℕ) [∀ M, NeZero (Ls M)] (lam : ℕ → ℝ) (φT : (M : ℕ) → ℝ → Ω → TorusField (Ls M)),
      Tendsto Ls atTop atTop → Tendsto lam atTop (𝓝 (criticalMass g)) →
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ M (x : TorusSite (Ls M)), ∫⁻ ψ, ENNReal.ofReal (ψ x ^ 4) ∂torusGibbs (Ls M) (lam M) g ≤ C) →
      (∀ M, IsTorusLangevinSolution (Ls M) (lam M) g (torusGibbs (Ls M) (lam M) g) (restrictNoise (Ls M) ξ) (φT M) P) →
      (∀ x : Site, Tendsto (fun M => ∫⁻ ω, ‖φT M 0 ω (toTorusSite (Ls M) x) - φ 0 ω x‖ₑ ^ 2 ∂P) atTop (𝓝 0)) →
      ∀ T : ℝ, 0 ≤ T → ∀ x : Site,
        Tendsto (fun M => ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖φT M t ω (toTorusSite (Ls M) x) - φ t ω x‖ₑ ^ 2 ∂P) atTop (𝓝 0)

/-- **Lemma 13.1** (`l.dynlimit`, paper lines 4463–4466, proof 4394–4398, "The dynamics at `λ_c`").

Paper: "For an initial field with the law `μ`, independent of the noise, equation (e.langevin) has exactly one solution such
that, for every `t`, the sum `∑_x e^{-|x|} sup_{t'≤t} φ(t',x)²` is finite. It is stationary and reversible. With the same noise,
and initial fields which converge to its initial field locally in `L²`, the stationary solutions on the tuned tori converge to
it locally in `L²`, uniformly for bounded times."

The conjunction of the three statements of Part I (existence, uniqueness, stationarity and reversibility, in the class of
`IsCriticalLangevin`, which contains the finiteness of the sum) and of the two statements above (the bound of line 4470 and the
torus convergence, stated for general sequences of tori, see `CriticalDynamicsTorusLimit.Stmt`). Each part has its own threshold
`g₀`; their minimum serves all. -/
def CriticalDynamicsAtCriticalMass.Stmt : Prop :=
  CriticalLangevinExists.Stmt ∧ CriticalLangevinUnique.Stmt ∧ CriticalLangevinStationaryReversible.Stmt ∧
    CriticalDynamicsSupBound.Stmt ∧ CriticalDynamicsTorusLimit.Stmt

/-- Background: the Langevin dynamics on a torus (a finite system with smooth coefficients, line 4452) has a solution from every
initial field independent of the values of the noise on `L²` (`noiseLpCoordinates`), for `g > 0` and every mass (the cubic
drift prevents explosion; the strong solution is a function of `φ₀` and of the Brownian motions `ξ(1_{[0,t]×{x}})`, which are
`L²` coordinates). Not in the paper; it makes `CriticalDynamicsTorusLimit.Stmt` non-vacuous. -/
def TorusLangevinExists.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (m g : ℝ), 0 < g →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ₀ : Ω → TorusField L) (μ : Measure (TorusField L)),
      IsWhiteNoise (torusNoiseIntensity L) ξ P → HasLaw φ₀ μ P →
      IndepFun φ₀ (noiseLpCoordinates (torusNoiseIntensity L) ξ) P →
        ∃ φ : ℝ → Ω → TorusField L, φ 0 = φ₀ ∧ IsTorusLangevinSolution L m g μ ξ φ P

/-- Background: the solution of the Langevin dynamics on a torus is unique in law: two solutions with the same initial law, on any
two probability spaces, have the same finite-dimensional laws at nonnegative times (pathwise uniqueness for the finite system
with the dissipative cubic drift and the Yamada–Watanabe argument: the solution is a measurable function of the initial field
and of the Brownian motions `ξ(1_{[0,t]×{x}})`, which are independent of it). Not in the paper (line 4452: "its solution started
from the Gibbs measure"); the torus kernel `𝖪_t` and symbol `𝒜_R` depend only on this law, so the proof of
`KernelTunedLimit.Stmt` can compare given torus solutions with those it builds on the space of `CriticalDynamicsTorusLimit.Stmt`.
(The values at the times `t ≥ 0` are a.e. measurable for every solution, being a.s. a continuous function of the initial field
and of continuous versions of those Brownian motions.) -/
def TorusLangevinUniqueLaw.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (m g : ℝ), 0 < g → ∀ μ : Measure (TorusField L),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L),
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : (ℝ × TorusSite L → ℝ) → Ω' → ℝ) (φ' : ℝ → Ω' → TorusField L),
      IsTorusLangevinSolution L m g μ ξ φ P → IsTorusLangevinSolution L m g μ ξ' φ' P' →
      ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
        P.map (fun ω i => φ (t i) ω) = P'.map (fun ω i => φ' (t i) ω)

/-- **Background: the torus dynamics started from the Gibbs measure is stationary and reversible** (paper line 4452: "On the
tuned torus of depth `M`, (e.langevin) with the mass `λ_M` is a finite system with smooth coefficients, and its solution
started from the Gibbs measure is stationary and reversible"). Used for the moments at positive times
in the proof of Lemma 13.1 (line 4469, (e.iterate) with the moments of (S3)), for the reversible semigroup form of the
correlation in the proof of Lemma 13.3 (lines 4533–4537), and in the proof of Theorem D (lines 4948, 4993–4997).

Lean form, on every torus, every mass and `g > 0` (the stated generality of `KernelTorus.Stmt`): every solution
(`IsTorusLangevinSolution`) whose initial law is the Gibbs measure has the Gibbs law at every time `t ≥ 0` (stationarity of
the one-time marginals; `HasLaw` includes the a.e. measurability of `φ(t)`, so that the laws below are those of measurable
maps), and for every horizon `T ≥ 0` the finite-dimensional laws at times in `[0,T]` are invariant under `t ↦ T − t`
(reversibility). Stationarity of the finite-dimensional laws follows from two reversals at horizons `T` and `T + h`. Proof:
the generator `∑_x(∂_x² − ∂_xH∂_x)` is symmetric on `L²(e^{-H}dφ)` (integration by parts, the drift is `−∇H` and the noise
has variance `2`), the finite system with the dissipative cubic drift is conservative, and the law of a solution is unique
(`TorusLangevinUniqueLaw.Stmt`). Neither non-explosion nor uniqueness in law alone gives it. -/
def TorusLangevinStationaryReversible.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L),
      IsTorusLangevinSolution L mass g (torusGibbs L mass g) ξ φ P →
      (∀ t : ℝ, 0 ≤ t → ProbabilityTheory.HasLaw (φ t) (torusGibbs L mass g) P) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
        P.map (fun ω i => φ (T - t i) ω) = P.map (fun ω i => φ (t i) ω)

/-- Background: the noise of a torus cut out of a white noise of `ℤ⁴` (`restrictNoise`) is a white noise of the torus, and a
random variable independent of the values of the noise of `ℤ⁴` on `L²` is independent of the values of the restricted noise
on `L²` (the extension by zero `h ↦ h̃` maps `L²` of the torus isometrically into `L²` of `ℤ⁴`, the box being a bijection onto
the torus, so each `L²` coordinate of the restricted noise is an `L²` coordinate of `ξ`). Makes the hypotheses "driven by the
same noise" and "independent of the noise" of `CriticalDynamicsTorusLimit.Stmt` satisfiable. -/
def RestrictNoiseIsWhite.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ),
    IsWhiteNoise latticeNoiseIntensity ξ P →
      IsWhiteNoise (torusNoiseIntensity L) (restrictNoise L ξ) P ∧
      ∀ (β : Type) [MeasurableSpace β] (X : Ω → β),
        IndepFun X (noiseLpCoordinates latticeNoiseIntensity ξ) P →
          IndepFun X (noiseLpCoordinates (torusNoiseIntensity L) (restrictNoise L ξ)) P

end Phi44
