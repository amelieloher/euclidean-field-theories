module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Background: the flow of the torus lies in the domain of its literal formulas

The flow `H_{m+1} = rgStep H_m` (`flowEnergy`), the laws `levelLaw = gibbsLaw H_m`, `spinLaw = torusGibbs`, the conditional laws
`conditionalLaw b H_m φ'` and `spinConditionalLaw`, the conditional expectations `condExpStep`, `spinCondExp`, `predict`, and the
bare derivative `bareDeriv` (a `deriv`) are literal formulas, total in Lean, with junk values outside their domain (`rgStep` is
`0` where an integral diverges, `gibbsLaw` the zero measure, `deriv` is `0`). Ruling D8: every statement that reads them must
assert the condition that makes them the paper's objects. The three statements below assert it for the physical flow at
**every** bare mass `λ` and every `g > 0`, on every torus of depth `M` and at every level, so they cover every read of these
formulas in Sections 8.4–8.7 (and later sections), and each statement of `S8b` that reads them names them in its
docstring. The paper uses these facts without comment: the energies are those of the densities of the observations (lines
274–287, 1651), and "since `g > 0`, the density of the spins and the observations is a smooth function of `λ` whose derivatives
are polynomials in the spins times the density" (line 2213).

Sources: `FlowLaws`, `FlowBareDerivative`, `PredictionIntegrable` and
(`PhysicalFlowDomain`), merged; the paper's standing range is `λ ∈ [-1, 1]` (line 1651), every `λ` is stronger and true.

* `FlowDomain.Stmt`: the normalisers of the spins, of the spins given `φ_0`, and of every `e^{-H_m}`, `m ≤ M`, are finite and
  positive (`HasGibbsDensity`, so the laws are probability measures, `HasGibbsDensity.isProbabilityMeasure`), and
  every step is in the domain of `rgStep` (`StepDomain`, equivalently every conditional law given `φ_{m+1}` has a density,
  `stepDomain_iff_hasGibbsDensity`).
* `FlowBareDerivative.Stmt`: `λ ↦ H_m(λ)(φ)` is differentiable at every `λ` and every field, and the derivative remainder of
  `Ḣ_m` is finite (some `ε` satisfies `DerivRemainderLE`, which contains `Ḣ_m ∈ C³` and the integrability of `Ḣ_m''` under
  the reference) for every rate `ϱ' > 0`, stiffness `ν ∈ [1/2, 2]` and mass `t ∈ (0, 1]`.
* `WavePredictionIntegrable.Stmt`: the waves of the spins are integrable under the law given `φ_0`, and each one-step
  conditional expectation in `predict` (the prediction of a wave) is applied to an integrable function.
* `FlowGaussianAverages.Stmt`: the Gaussian averages `E_{ν,t}[∂^k H_m(λ)]`, `k ∈ {2, 4, 6}`, that the
  coordinates read are jointly `C¹` in `(λ, ν, t)`, and their `λ`-derivative is `ℓ_m² E_{ν,t}[∂^k Ḣ_m]` (differentiation
  under the Gaussian average). `FlowBareDerivative.Stmt` does not give this: it differentiates at each field separately.

Proof. `e^{-gibbsEnergy}` and `e^{-spinPotential}` are integrable by the quartic term.
`e^{-H_0}` is integrable (`∫ e^{-v} < ∞` by the quartic term and `⟨φ, (-Δ)B⁻¹φ⟩ ≥ 0`). If `e^{-H_m}` is integrable, every slice
`e^{-H_m(φ) - ½|Tφ - φ'|²} ≤ e^{-H_m(φ)}` is integrable (`StepDomain`) with positive integral, and by Tonelli
`∫ e^{-H_{m+1}} = (2π)^{|Λ_{m+1}|/2} ∫ e^{-H_m}`. The `λ`-derivatives are conditional means of `½∑φ²` and their field derivatives
are conditional cumulants of the spins given `φ_m`, which grow at most polynomially in `φ_m` since `g > 0`; this gives `C³`,
integrability under every Gaussian, and finiteness of the third-derivative ratio against `⟦1⟧_{ϱ'}(·; φ)`, which grows
exponentially in `φ`. The waves are linear, and the spin posteriors and the conditional laws have Gaussian tails.
For `FlowGaussianAverages.Stmt`: the mixed derivatives in `(λ, φ)` of `H_m` are dominated, locally uniformly
in `λ`, by a polynomial in `φ` (posterior moments of the spins, bounded by integration by parts against the positive quartic),
and the Gaussian density of `C_m(ν, t)` is smooth in `(ν, t)` for `ν, t > 0` with locally uniformly bounded covariance; then
dominated differentiation under the integral gives the joint `C¹` and the derivative formula.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- **Background: the laws of the flow.** For every `b, Q ≥ 1`, depth `M`, bare mass `λ` and `g > 0`: the Gibbs law of
the spins, the laws of the spins given `φ_0`, and the laws `∝ e^{-H_m}` of `φ_m`, `m ≤ M`, have finite positive normalisers, and
`H_m` is in the domain of the step for `m < M` (every slice of `e.Rmap` is integrable). Paper lines 274–287, 396, 901, 1651. -/
def FlowDomain.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], ∀ mass g : ℝ, 0 < g →
    HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) mass g) ∧
    (∀ φ₀ : TorusField (levelSide Q b M 0), HasGibbsDensity (spinPotential (levelSide Q b M 0) mass g φ₀)) ∧
    (∀ m ≤ M, HasGibbsDensity (flowEnergy b Q M mass g m)) ∧
    ∀ m : ℕ, m + 1 ≤ M → StepDomain b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m)

/-- **Background: the flow differentiated in the bare mass.** For every `b, Q ≥ 1`, depth `M`, bare mass `λ`, `g > 0` and
level `m ≤ M`: `λ ↦ H_m(λ)(φ)` is differentiable at `λ` for every field `φ` (so `bareDeriv` is the paper's `Ḣ_m`), and for every
`ϱ' > 0`, `ν ∈ [1/2, 2]`, `t ∈ (0, 1]` the derivative remainder of `Ḣ_m` at `(ν, t)` is finite (some `ε` satisfies
`DerivRemainderLE`; in particular `Ḣ_m` is `C³` and `Ḣ_m''` is integrable under the reference). Paper lines 2185–2193, 2213. -/
def FlowBareDerivative.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], ∀ mass g : ℝ, 0 < g → ∀ m ≤ M,
    (∀ φ : TorusField (levelSide Q b M m), DifferentiableAt ℝ (fun l => flowEnergy b Q M l g m φ) mass) ∧
    ∀ ϱ' : ℝ, 0 < ϱ' → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∃ ε : ℝ, DerivRemainderLE b m (levelSide Q b M m) ϱ' ν t
        (bareDeriv b m (fun l => flowEnergy b Q M l g m) mass) ε

/-- **Background: the prediction of a wave is a chain of true conditional expectations.** For every `b, Q ≥ 1`, depth
`M`, bare mass `λ`, `g > 0` and momentum `p` of the torus of side `L`: the wave `X` of the spins is integrable under the law of
the spins given every `φ_0`, and for `m < M` the prediction `E[X | φ_m]` (transported to the side of the step) is integrable
under the law of `φ_m` given every `φ_{m+1}`. Paper lines 2484–2488. -/
def WavePredictionIntegrable.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], ∀ mass g : ℝ, 0 < g → ∀ p : TorusSite (levelSide Q b M 0),
    (∀ φ₀ : TorusField (levelSide Q b M 0), Integrable (wave p) (spinConditionalLaw (levelSide Q b M 0) mass g φ₀)) ∧
    ∀ (m : ℕ) (h : m + 1 ≤ M) (φ' : TorusField (levelSide Q b M (m + 1))),
      Integrable (transportFun (levelSide_succ Q b M m h) (predict b Q M mass g (wave p) m))
        (conditionalLaw b (stepEnergy b Q M mass g m) φ')

/-- **Background: the Gaussian averages of the flow are differentiable in the parameters**. For every
odd `b ≥ 3`, even `Q`, depth `M`, bare mass `λ`, `g > 0`, level `m ≤ M`, stiffness `ν ∈ [1/2, 2]`, mass `t ∈ (0, 1]`,
`k ∈ {2, 4, 6}` and sites `xs`, with `H(λ) = H_m(λ)` the energy of the flow and `F(λ, ν, t) = E_{ν,t}[∂^k H(λ)(φ_m)](xs)`:
`λ ↦ H(λ)(φ)` is differentiable at `λ` for every field, `∂^k H(λ)` is integrable under the reference, `Ḣ_m = bareDeriv` is
`C^k` with `∂^k Ḣ_m` integrable under the reference, `F` is `C¹` near `(λ, ν, t)` jointly, and
`∂_λ F(·, ν, t) = ℓ_m² E_{ν,t}[∂^k Ḣ_m(φ_m)](xs)` at `λ` (in particular `∂_λ E_{ν,t}[H_m''] = ℓ_m² E_{ν,t}[Ḣ_m'']`).

Paper: Step 1 of the proof of Proposition 8.13 (lines 2213–2219: "since `g > 0`, the density of the spins and the observations
is a smooth function of `λ` …"), the implicit function theorem in `(λ, θ')` of Proposition 8.16 (lines 2373–2381), and the
differentiated fit of Proposition 8.17 (lines 2419–2423, 2438–2444). These proofs differentiate the fitted averages `E_{ν,t}[H_m'']`,
`E_{ν,t}[∂⁴H_m]`, `E_{ν,t}[∂⁶H_m]` in `λ`, `ν` and `t` together; `FlowBareDerivative.Stmt` (differentiability at each field)
does not imply this (there is a family with uniformly bounded field derivatives whose average Hessian is `|λ|`),
and the fitted-equation statements of `S8a` fix the energy. Used by the proofs of `BareMassStep.Stmt`,
`MovingStop.Stmt` and `FixedLevelFlow.Stmt`; at the start of a step (side `b * levelSide (m + 1)`) it is read through
`stepEnergy_eq` and the transport of `Defs/Flow.lean`. -/
def FlowGaussianAverages.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
    ∀ mass g : ℝ, 0 < g → ∀ m ≤ M, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k ∈ ({2, 4, 6} : Finset ℕ),
    ∀ xs : Fin k → TorusSite (levelSide Q b M m),
      let H := fun l => flowEnergy b Q M l g m
      let F := fun l a s => refAvgDeriv b m (levelSide Q b M m) a s k (H l) xs
      (∀ φ, DifferentiableAt ℝ (fun l => H l φ) mass) ∧
      Integrable (fun φ => derivEntry k (H mass) φ xs)
        (refLaw b m (levelSide Q b M m) ν t) ∧
      ContDiff ℝ k (bareDeriv b m H mass) ∧
      Integrable (fun φ => derivEntry k (bareDeriv b m H mass) φ xs)
        (refLaw b m (levelSide Q b M m) ν t) ∧
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (mass, ν, t) ∧
      HasDerivAt (fun l => F l ν t)
        (((b : ℝ) ^ m) ^ 2 *
          refAvgDeriv b m (levelSide Q b M m) ν t k (bareDeriv b m H mass) xs) mass

end Phi44
