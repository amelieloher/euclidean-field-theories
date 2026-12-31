module

public import SigmaModel.Statements.Main

/-! # p.field.rate (L8243–L8306)

The two parts of `FieldRates`, each with its own threshold in `β`. They are recombined in
`fieldRates_of_parts`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace SigmaModel

/-- p.field.rate/sobolev (L8243–L8248, L8278–L8306): the first part of `FieldRates`. -/
def FieldSobolevRate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
  ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h → ∀ T₀ : ℝ, 0 < T₀ →
    ∀ ε : ℝ, 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → PathSpace n ε T₀) (Y : Ω' → PathSpace n ε T₀),
        (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧
        IsLimitPath P' E W h χ Y ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o))
          (P'.map fun o => (E o, Y o))
          (C * min r (B ^ (1 / 6 : ℝ)) ^ (-(min 1 ε / 16384)))

/-- p.field.rate/profiles (L8249–L8277): the second part of `FieldRates`. -/
def FieldProfileRate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
  ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h → ∀ T₀ : ℝ, 0 < T₀ →
    ∀ ρ : ℝ, 0 < ρ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      ∀ (k : ℕ) (K : ℝ) (f : Fin k → E2 → ℝ), 1 ≤ k → 1 ≤ K → (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i x, f i x ≠ 0 → ∀ j, |x j| ≤ ρ) →
        (∀ i, ∀ m ≤ 10, ∀ x, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ K) →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → ProfilePath n k T₀) (Y : Ω' → ProfilePath n k T₀),
        (∀ o t i c, X o t (i, c) = (∫ x, f i x • anchoredField β r B h (fun t => q t o) t x) c) ∧
        (∀ t i, ∀ᵐ o ∂P', ∀ c, Y o t (i, c) = limitField E W h t (f i) o c) ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o))
          (P'.map fun o => (E o, Y o))
          (C * K * (k : ℝ) ^ (5 / 4 : ℝ) * min r (B ^ (1 / 6 : ℝ)) ^ (-(1 / 256 : ℝ)))

end SigmaModel
