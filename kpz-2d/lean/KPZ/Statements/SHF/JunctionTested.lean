module

public import KPZ.Statements.SHF.Junction

/-!
# Proposition 3.4 of the SHF paper: tested path measures

Source: `paper-shf/sections/03-junction.tex`, Section 3.5, Proposition 3.4 (`p.tested`),
(e.tested), (e.tested.normalised).

"In the setting and under the assumptions of Theorem 3.1, let `Φ` be a bounded measurable function
of the path, which may also depend on `F_{J₀}`. Then
`E[(𝐌^I(Φ) - 𝐌^{I∖J₀}(Φ))² | F_{J₀}] ≤ C ‖Φ‖²_∞ Λ_J e^{2G^{I∖J₀}_{s,t}[ω]} / (1 + log(2/ς))`,
`E[|𝐏^I(Φ) - 𝐏^{I∖J₀}(Φ)| | F_J] ≤ C ‖Φ‖_∞ / (1 + log(2/ς))^{1/2}`."

Lean form: the setting is that of `Junction.partFine` (see `KPZ.Statements.SHF.Junction`).
* `Φ : Ω → Path → ℝ` is jointly measurable for `F_{J₀} ⊗ Borel(Path)` (a function of the path
  that may depend on `F_{J₀}`), with `|Φ| ≤ M` (`M` plays the role of `‖Φ‖_∞`).
* `𝐌^I(Φ) = ∫ Φ d(pathMeasure … I …)` and `𝐏^I(Φ) = ∫ Φ d(pathLaw … I …)` are Bochner integrals,
  `e^{G^{I∖J₀}} = mass … (I \ middleHalf a b) …`.
* Conditional bounds are stated as integrals over `B` in the conditioning σ-algebra, as in
  `Junction.partFine`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Proposition 3.4 (`p.tested`)**, (e.tested) and (e.tested.normalised) of the SHF paper.
See the module docstring for the form. -/
def Tested.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
    ∀ 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}, Measurable[𝓗.1] (fun ω => ν ω) →
      noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ) ≤ 𝓗.1 →
      Indep 𝓗.1 (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P →
      (∀ᵐ ω ∂P, mass η d v ξ I s t ν ω ≠ ⊤) →
    ∀ (Φ : Ω → Path → ℝ) (M : ℝ),
      Measurable[(𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)).prod inferInstance]
        (Function.uncurry Φ) →
      (∀ ω X, |Φ ω X| ≤ M) →
    (∀ B : Set Ω, MeasurableSet[𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)] B →
      (∫⁻ ω in B, ENNReal.ofReal (((∫ X, Φ ω X ∂pathMeasure η d v ξ I s t ν ω) -
          ∫ X, Φ ω X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t ν ω) ^ 2) ∂P) ≤
        ENNReal.ofReal (C * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
          ∫⁻ ω in B, junctionProfile η d v ξ I s t ν a b ω *
            mass η d v ξ (I \ middleHalf a b) s t ν ω ^ 2 ∂P) ∧
    ∀ B : Set Ω, MeasurableSet[𝓗.1] B →
      (∫⁻ ω in B, ENNReal.ofReal |(∫ X, Φ ω X ∂pathLaw η d v ξ I s t ν ω) -
          ∫ X, Φ ω X ∂pathLaw η d v ξ (I \ middleHalf a b) s t ν ω| ∂P) ≤
        ENNReal.ofReal (C * M / Real.sqrt (1 + Real.log (4 / (b - a)))) * P B

end KPZ.SHF
