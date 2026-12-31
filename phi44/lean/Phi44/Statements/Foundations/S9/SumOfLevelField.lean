module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Background: the sum of the field at level `n` (`e.sumY`, paper line 2708)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44

/-- **`e.sumY`** (paper line 2708), a step that the paper takes from the definition of the observations: "Summing the
definition of `φ_n` over the sites of its torus, we get `∑_x φ_n(x) = ℓ_n^{-3} ∑_x φ(x) + ξ̄_n`, where `ξ̄_n` is a centred
Gaussian variable, independent of `φ`, with variance `(L/ℓ_n)⁴(τ_n + ℓ_n^{-2}/64)`."

Form. The project has no joint law of `φ, φ_0, …, φ_M`; the observation `φ_n` has the law `levelLaw b Q M λ g n` (density
`e^{-H_n}`, Section 8) and the spins `spinLaw b Q M λ g = torusGibbs` (Section 7). The identity is written for the laws: the
law of `∑_x φ_n(x)` is the law of `ℓ_n^{-3} ∑_x φ(x)` convolved with the centred Gaussian law of that variance. This is what its
uses take from it (second moments, line 2820; first absolute moments, line 2851). Its proof is the Markov property of the chain
(`φ_0 = Bφ + ξ`, `φ_{j+1} = Tφ_j + ξ_{j+1}`, lines 274–284) with Proposition 7.5 and `e.Rmap`; it holds at every bare mass and
`g > 0`, and every level `n ≤ M`. `b` is odd (the blocks of `T` tile the torus); `L/ℓ_n = levelSide Q b M n`.

The statement reads `levelLaw = gibbsLaw H_n` (with `H_n = flowEnergy`, built by `rgStep`) and
`spinLaw = torusGibbs`; it asserts that the steps up to level `n` are in `StepDomain`, that `e^{-H_n}` and `e^{-gibbsEnergy}`
have finite positive normalisers (`HasGibbsDensity`), as in `Phi44.FlowDomain.Stmt`. -/
def SumOfLevelField.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], Odd b → ∀ (mass g : ℝ), 0 < g → ∀ n : ℕ, n ≤ M →
    (∀ m : ℕ, m + 1 ≤ n → StepDomain b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m)) ∧
    HasGibbsDensity (flowEnergy b Q M mass g n) ∧ HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) mass g) ∧
    (levelLaw b Q M mass g n).map (fun ψ => ∑ x, ψ x) =
      ((spinLaw b Q M mass g).map fun φ => ((b : ℝ) ^ n)⁻¹ ^ 3 * ∑ x, φ x) ∗
        gaussianReal 0 (Real.toNNReal ((levelSide Q b M n : ℝ) ^ 4 * (tau b n + ((b : ℝ) ^ n)⁻¹ ^ 2 / 64)))

end Phi44
