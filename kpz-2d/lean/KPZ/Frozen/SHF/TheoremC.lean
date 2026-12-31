module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Fluctuations.TheoremC
public import KPZ.Statements.SHF.Fluctuations

/-!
# Theorem C of paper 3: fluctuations of the flow

Source: `paper-shf/sections/01-introduction.tex:191-219`. The statement is `KPZ.SHF.TheoremC.Stmt` of
`KPZ/Statements/SHF/Fluctuations.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem C of paper 3**: fluctuations of the flow. -/
theorem theoremC :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ η : Mollifier, ∃ δ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 < C ∧ 0 < c ∧
    ∃ (Cp : ℝ → ℝ) (Cpα : ℝ → ℝ → ℝ), (∀ p, 0 < Cp p) ∧ (∀ p α, 0 < Cpα p α) ∧
    -- (a), second sentence: one scaling class
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ → ∀ θ θ' : ℝ, thetaStar η ≤ θ' → θ' ≤ θ →
        let A1 : ℝ → ℝ := fun θ => flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1
        C⁻¹ * Real.exp (δ * (θ - θ')) ≤ A1 θ / A1 θ' ∧
          A1 θ / A1 θ' ≤ C * Real.exp ((1 / 2 - δ) * (θ - θ'))) ∧
    -- (d), (e): thresholds uniform over limit points
    (∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ θ₀ Cb : ℝ, 0 < Cb ∧ ∃ Cpb : ℝ → ℝ, (∀ p, 0 < Cpb p) ∧
      ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Flow Ω), IsLimitPoint η θ P Z → θ₀ ≤ θ →
        let A := flowSize P Z (unitLength η θ ^ 2) 1
        let G := flowGain Z b 0 1 0 0
        Cb⁻¹ * A ≤ 1 + Real.sqrt (variance G P) ∧ 1 + Real.sqrt (variance G P) ≤ Cb * A ∧
        ∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω => G ω - gammaZero η θ P Z * (1 - 2 * b) * Real.exp θ)
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpb p * A)) ∧
    (∀ d : ℝ, 0 < d → ∃ θ₀ Cd : ℝ, 0 < Cd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
      ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Flow Ω), IsLimitPoint η θ P Z →
        let D : Ω → ℝ := fun ω =>
          Real.log (Z 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal
        let γ := gammaZero η θ P Z * Real.exp θ
        let A := flowSize P Z (unitLength η θ ^ 2) 1
        P.map D = P.map (fun ω =>
          Real.log (Z 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal) ∧
        (θ₀ ≤ θ →
          (∀ p : ℝ, 1 ≤ p →
            eLpNorm (fun ω => D ω - γ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpd p * A)) ∧
          Cd⁻¹ * A ≤ 1 + Real.sqrt (variance D P) ∧ 1 + Real.sqrt (variance D P) ≤ Cd * A ∧
          (∀ x : ℝ, 0 ≤ x → P {ω | D ω ≤ γ - x * A} ≤
            ENNReal.ofReal (Cd * Real.exp (-x ^ 2 / Cd))) ∧
          (∀ x : ℝ, 0 ≤ x → x ≤ c * A → ENNReal.ofReal (c * Real.exp (-C * x ^ 2)) ≤
            P {ω | γ + x * A ≤ D ω}))) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z →
      let R2 := unitLength η θ ^ 2
      let A := flowSize P Z R2
      -- (a), first sentence
      (∀ S T : ℝ, R2 ≤ S → S ≤ T →
        C⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ C * (T / S) ^ (1 / 2 - δ)) ∧
      -- (b), tails with absolute constants
      (∀ (b T : ℝ) (x y : Plane), 0 < b → 2 * b < T →
        let G := flowGain Z b 0 T x y
        let sd := 1 + Real.sqrt (variance G P)
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / sd)) ∂P) ≤
          ENNReal.ofReal C₁ ∧
        (∀ a a' : ℝ, P {ω | G ω ∈ Set.Icc a a'} ≤ ENNReal.ofReal (C₁ * (1 + (a' - a)) / sd)) ∧
        ConcaveOn ℝ Set.univ
          (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ G q.1 + q.2}).toReal)) ∧
      -- (b), the supremum
      (∀ T α p : ℝ, 2 * R2 < T → 0 < α → 1 ≤ p →
        ∃ M : Ω → ℝ,
          (∀ᵐ ω ∂P, ∀ x y : Plane,
            |flowGain Z R2 0 T (flowRadius P Z R2 T • x) (flowRadius P Z R2 T • y) ω -
              gammaZero η θ P Z * Real.exp θ * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
          eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * A T)) ∧
      -- (c)
      (∀ b T p : ℝ, 0 < b → 2 * max b R2 < T → 1 ≤ p →
        eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω - flowGain Z R2 0 T 0 0 ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * (1 + max (Real.log (R2 / b)) 0 + if R2 < b then b / R2 else 0))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremC.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
