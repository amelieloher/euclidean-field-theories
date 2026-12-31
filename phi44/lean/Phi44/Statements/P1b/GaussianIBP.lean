module

public import Phi44.Defs.P1b.Critical
public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem E (`t.BL`, paper line 254): approximate Gaussian integration by parts
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- **Theorem E** (`t.BL`, paper line 254, "Approximate Gaussian integration by parts").

Paper (setting, lines 245–251): `μ` is the law of the critical field, `∂` the closure in `L²(μ)` of the gradient on smooth
functions of finitely many spins, `Π` the orthogonal projection of `L²(μ)` on the closed span of the spins; the form
`F ↦ ‖∂F − 𝔼[∂F]‖²` is closed on `dom ∂ ∩ ker Π`, and `ℬ` is its self-adjoint operator in `ker Π`.
Theorem: "Let `g` be sufficiently small. For every `R ≥ 1` and every `F` in the range of the spectral projection of `ℬ` on
`[0, R^{-2}]`, `R‖𝔼[∂F]‖ ≤ C(g^{-1} + log R)^{-1}‖F‖` (e.BL). For every `F` in the domain of `∂`,
`‖𝔼[∂F] − ∂ΠF‖² ≤ (η_∞^{-1} − 1)‖∂F − 𝔼[∂F]‖²` (e.BLtwo) and `‖∂ΠF‖² ≤ η_∞^{-1}‖∂F‖²` (e.BLthree). Both constants are optimal."

Encoding (`Phi44.Defs.P1b.Gradient`): `(F, V) ∈ gradGraph μ` is "`F ∈ dom ∂`, `∂F = V`"; `meanGrad μ V = 𝔼[∂F] ∈ ℓ²`;
`centredField μ V = ∂F − 𝔼[∂F]`; `Lp.const 2 μ (meanGrad μ V) − W = 𝔼[∂F] − ∂ΠF` with `W = ∂ΠF`; `linearPart μ = Π`;
`SlowOperatorApply μ F H` is "`F ∈ dom ℬ`, `ℬF = H`". Norms are those of `L²(μ)`, `ℓ²(ℤ⁴)`, `L²(μ; ℓ²(ℤ⁴))`.

Differences of form.
* (e.BL) is stated for the paper's class: `F` in the range of the spectral projection of `ℬ` on `[0, R^{-2}]`, encoded without
  the spectral theorem (which Mathlib lacks for unbounded operators) by `InSlowSpectralRange μ (R^{-2}) F`: `F ∈ dom ℬⁿ` and
  `‖ℬⁿF‖ ≤ R^{-2n}‖F‖` for every `n`, which for the nonnegative self-adjoint `ℬ` is the range of `1_{[0,R^{-2}]}(ℬ)`.
  The paper's proof (line 5056) uses only `‖(ℬ + R^{-2})F‖ ≤ 2R^{-2}‖F‖`, which holds on the larger class
  `‖ℬF‖ ≤ R^{-2}‖F‖` (`Phi44.InSlowSpectralRange.exists_slowOperatorApply`); the bound may be proved there.
* The conclusion includes what the setting asserts and the statement presupposes: `μ` is a probability measure; `∂` is
  closable (`GradientClosable`; the closure is an operator); `ΠF ∈ dom ∂` for `F ∈ dom ∂` (proved in the paper's proof,
  line 5018), so that (e.BLtwo) and (e.BLthree) are not vacuous. (e.BLtwo) and (e.BLthree) are stated for every pair of
  gradients `V` of `F` and `W` of `ΠF`, which is the paper's statement since `∂` is closable.
* The conclusion contains `CriticalLawWellDefined g` (the critical mass and the critical law are the paper's) and
  `η_∞ > 0` (the infimum defining `η_∞` is over a nonempty set). The stiffness and Green-function conditions of
  `CriticalObjectsWellDefined` are not asserted: neither the theorem nor its proof (lines 5014–5059) reads `ν_∞` or `G₀`
  there. That `SlowOperatorApply` is the graph of the paper's `ℬ` is the background
  `Phi44.CriticalSlowForm.Stmt`.
* "Optimal": for every smaller constant the inequality fails for some `F`.
* With `η_∞ = criticalMobility g` defined as the infimum of line 270, (e.BLthree) and its optimality amount to `η_∞ > 0`;
  the paper's content "the optimal constant is the mobility of the dynamics" is carried by Theorem D, Proposition 1.3 and
  `Phi44.MobilityEqLimit.Stmt`, which identify this infimum with the dynamics.
* `C` does not depend on `g` (line 119): `∃ C, ∃ g₀ > 0, ∀ g ∈ (0, g₀)`. -/
def ApproxGaussianIBP.Stmt : Prop :=
  ∃ C : ℝ, ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧ 0 < criticalMobility g ∧
    ∃ _ : IsProbabilityMeasure (criticalLaw g),
      GradientClosable (criticalLaw g) ∧
      (∀ F V, (F, V) ∈ gradGraph (criticalLaw g) → linearPart (criticalLaw g) F ∈ gradDomain (criticalLaw g)) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ F : L2 (criticalLaw g), InSlowSpectralRange (criticalLaw g) (R ^ 2)⁻¹ F →
        ∀ V, (F, V) ∈ gradGraph (criticalLaw g) →
          R * ‖meanGrad (criticalLaw g) V‖ ≤ C * (g⁻¹ + Real.log R)⁻¹ * ‖F‖) ∧
      (∀ F V W, (F, V) ∈ gradGraph (criticalLaw g) → (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) →
        ‖Lp.const 2 (criticalLaw g) (meanGrad (criticalLaw g) V) - W‖ ^ 2 ≤
            ((criticalMobility g)⁻¹ - 1) * ‖centredField (criticalLaw g) V‖ ^ 2 ∧
          ‖W‖ ^ 2 ≤ (criticalMobility g)⁻¹ * ‖V‖ ^ 2) ∧
      (∀ c < (criticalMobility g)⁻¹ - 1, ∃ F V W, (F, V) ∈ gradGraph (criticalLaw g) ∧
        (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) ∧
        c * ‖centredField (criticalLaw g) V‖ ^ 2 <
          ‖Lp.const 2 (criticalLaw g) (meanGrad (criticalLaw g) V) - W‖ ^ 2) ∧
      (∀ c < (criticalMobility g)⁻¹, ∃ F V W, (F, V) ∈ gradGraph (criticalLaw g) ∧
        (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) ∧ c * ‖V‖ ^ 2 < ‖W‖ ^ 2)

end Phi44
