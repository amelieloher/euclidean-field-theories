module

public import KPZ.Defs.TrialOperators
public import KPZ.Statements.Window
public import Mathlib.Analysis.Analytic.Basic

/-! The weak coordinate and its finite Taylor expansions. -/

@[expose] public noncomputable section

namespace KPZ.Foundations

/-- The inverse coordinate in Section 6.2, the weak window there,
and the fixed-cutoff limit used in Step 1 of the proof of Proposition 7.5. -/
def WeakCouplingCoordinate.Stmt : Prop :=
  ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∃ invCutoff : ℝ → ℝ, AnalyticAt ℝ invCutoff 0 ∧ invCutoff 0 = 0 ∧
      (∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) u₀,
        let v := invCutoff (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi))))
        WeakCoupling η u₀ d v ∧ referenceCoupling η d v = u) ∧
      (∀ d v, WeakCoupling η u₀ d v →
        let u := referenceCoupling η d v
        v = invCutoff (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi)))) ∧
        v ≤ u ∧ Window 1 d v ∧ Real.log (1 / d) / (2 * Real.pi) < 1 / v) ∧
      ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ v ∈ Set.Ioc (0 : ℝ) δ, WeakCoupling η u₀ d v ∧
          |referenceCoupling η d v / v - 1| ≤ C * v

/-- Change of units for the reciprocal in (6.4), Section 6.2 and Step 3 of the proof of
Lemma 6.6, including a smaller radius in the annular branch. The hypotheses keep the new cutoff at
most one and the new reciprocal positive. -/
def ReferenceCouplingChangeUnits.Stmt : Prop :=
  ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ d v, WeakCoupling η u₀ d v → ∀ a : ℝ, d ≤ a →
      let u := referenceCoupling η d v
      let b := Real.log a / (2 * Real.pi)
      u * b < 1 →
      WeakCoupling η (u / (1 - u * b)) (d / a) v ∧
      (referenceCoupling η (d / a) v)⁻¹ = u⁻¹ - b ∧
      referenceCoupling η (d / a) v = u / (1 - u * b)

/-- Finite Taylor bound replacing the Cauchy estimate in Step 3 of the proof of Lemma 6.6 and in
the proof of Lemma 6.7.
Here `B` bounds the annular logarithmic slopes and, when there is a bare factor,
the cutoff logarithm divided by `2π`. The coefficients of the all-annular product
are exactly `annularTrialCoefficient`. -/
def TrialStrengthProductTaylor.Stmt : Prop :=
  ∀ (η : Mollifier) (K : ℕ), ∃ c u₀ C : ℝ, 0 < c ∧ 0 < u₀ ∧ 0 < C ∧
    ∀ (d scale B : ℝ) (D : ℕ → ℝ), 0 < d → d ≤ 1 → 0 < scale → 0 ≤ B →
    (∀ h < K, 0 < D h) →
    (∀ h < K, 2 * (d / scale) ≤ D h →
      |Real.log (D h * scale) / (2 * Real.pi)| ≤ B) →
    (∀ h < K, D h < 2 * (d / scale) → Real.log (1 / d) / (2 * Real.pi) ≤ B) →
    ∃ b : ℕ → ℕ → ℝ,
      (∀ q a, q ≤ K → a ≤ K →
        |b q a| ≤ C * (1 + B) ^ a ∧ (a < q → b q a = 0) ∧
        ((∀ h < q, 2 * (d / scale) ≤ D h) → b q a = annularTrialCoefficient scale D q a)) ∧
      ∀ v, WeakCoupling η u₀ d v →
        let u := referenceCoupling η d v
        u * (1 + B) ≤ c → ∀ q J : ℕ, q ≤ J → J ≤ K →
          |(∏ h ∈ Finset.range q, trialStrength η (d / scale) v (D h)) -
            ∑ a ∈ Finset.range (J + 1), u ^ a * b q a| ≤
              C * (1 + B) ^ (J + 1) * u ^ (J + 1)

/-- The finite binomial re-expansion (6.11), Section 6.5.
The real parameter `b` is `log λ / (2π)` in both applications. Bound the Taylor
remainder of `(1-x)⁻ʲ` on `[0,1/2]` with Mathlib's `taylor_mean_remainder_bound`. -/
def RescaledCouplingPowerTaylor.Stmt : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k →
    ∀ u b : ℝ, 0 < u → 0 ≤ b → u * b ≤ 1 / 2 →
      |(u / (1 - u * b)) ^ j - ∑ m ∈ Finset.Icc j k,
        ((m - 1).choose (j - 1) : ℝ) * b ^ (m - j) * u ^ m| ≤
        C * (1 + b) ^ k * u ^ (k + 1)

end KPZ.Foundations
