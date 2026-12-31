module

public import Phi44.Defs.P1b.Critical

/-!
# Background statements for `∂`, `ℬ` and the symbol `𝒜_R`

* `CriticalGradientClosable.Stmt` (background; presupposed by the paper at line 245, "the closure in `L²(μ)` of the
  gradient"): the gradient on smooth functions of finitely many spins is closable in `L²(μ)` for the critical field. Its proof
  uses that the finite-dimensional marginals of a Gibbs measure have positive smooth densities. Also a conjunct of Theorem E.
* `CriticalSymbolExpansion.Stmt` (the paper's: line 221, Lemma 13.3 (i) `l.kernel`, Lemma 13.8 `l.analytic`, and the
  definition e.nuR, line 223): for every `R > 0`, `SymbolWellDefined` (the correlations exist and are differentiable for
  `t > 0` with absolutely summable derivatives, the integrand of e.AR is integrable at every real momentum, `1/𝒜_R` is real and
  positive on all of `ℝ⁴`, the limit defining `ν(R)` exists), and
  `𝒜_R(p) = η(R)^{-1}R^{-2} + ν(R)|p|² + O_R(|p|⁴)` with the coefficients `dynMobilityAt`, `dynStiffnessAt`. This is what makes
  `η(R)` and `ν(R)` the paper's numbers. The analytic extension of `𝒜_R` to a complex strip (used at line 5109) is the content
  of Lemma 13.8 and belongs to its statement (Section 13), not to this certificate of the definitions.
* `CriticalSlowForm.Stmt` (the paper's, lines 247–251, proved at lines 5016–5036): for the critical law, `F ↦ 𝔼[∂F]` is bounded
  (two integrations by parts, line 5019), the form domain `dom ∂ ∩ ker Π` is dense in `ker Π`, and `ℬ + s` is invertible from
  `dom ℬ` onto `ker Π` for every `s > 0` (closed coercive form). With `CriticalGradientClosable.Stmt` this makes
  `SlowOperatorApply` the graph of the paper's self-adjoint operator `ℬ`.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- Background (line 245): for `g` small the gradient is closable in `L²(μ)` of the critical field. -/
def CriticalGradientClosable.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀, GradientClosable (criticalLaw g)

/-- Lines 203–205 with Lemmas 13.3 (i) and 13.8: for every solution of the critical dynamics and every `R > 0`, the definitions
of the symbol are the paper's (`SymbolWellDefined`), and (e.nuR) holds:
`|𝒜_R(p) − η(R)^{-1}R^{-2} − ν(R)|p|²| ≤ C|p|⁴` for `|p| < δ`, with `C, δ` depending on `R` (and `g`). -/
def CriticalSymbolExpansion.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ R : ℝ, 0 < R →
      SymbolWellDefined φ P R ∧
      ∃ C δ : ℝ, 0 < δ ∧ ∀ p : Fin 4 → ℝ, euclidNorm p < δ →
        ‖dynSymbol φ P R p - ((dynMobilityAt φ P R)⁻¹ * ((R : ℂ) ^ 2)⁻¹ +
          dynStiffnessAt φ P R * (euclidNorm p : ℂ) ^ 2)‖ ≤ C * euclidNorm p ^ 4

/-- Lines 229–233 (proof at lines 5016–5036): for `g` small, under the critical law, the mean gradient is bounded on the domain
of `∂`, the form domain is dense in `ker Π`, and for every `s > 0` and `U ∈ ker Π` the equation `ℬF + sF = U` has exactly one
solution `F ∈ dom ℬ`. -/
def CriticalSlowForm.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    ∃ _ : IsProbabilityMeasure (criticalLaw g),
      GradientClosable (criticalLaw g) ∧
      (∃ C : ℝ, ∀ (F : L2 (criticalLaw g)) (V : VecL2 (criticalLaw g)),
        (F, V) ∈ gradGraph (criticalLaw g) → ‖meanGrad (criticalLaw g) V‖ ≤ C * ‖F‖) ∧
      (slowFormDomain (criticalLaw g)).topologicalClosure = (spinSpan (criticalLaw g)).toSubmoduleᗮ ∧
      ∀ s : ℝ, 0 < s → ∀ U : L2 (criticalLaw g), U ∈ (spinSpan (criticalLaw g)).toSubmoduleᗮ →
        ∃! F : L2 (criticalLaw g), ∃ H : L2 (criticalLaw g),
          SlowOperatorApply (criticalLaw g) F H ∧ H + s • F = U

end Phi44
