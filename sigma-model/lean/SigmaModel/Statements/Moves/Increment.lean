module

public import SigmaModel.Defs.Moves.Increment

/-! u.cpt.local-drop-test (P2:L1726–1738, L1769). Local increment and time differences. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- Retraction to a square about the changed set, moved to the centre of one free axis with both
orientations, or to the reference when both axes are free. P2:L1726–1729, L1769. The equality on
matches is exact, which the increment bound P2:L966–970 alone does not give. -/
def CompactLocalIncrement.Stmt : Prop :=
  ∃ κ : ℕ, 0 < κ ∧ ∀ n : ℕ, 3 ≤ n → ∀ C c agr τ : ℝ, 0 < C → 0 < c → 0 < agr → 0 < τ → τ < 1 →
    ∀ s₀ s l : ℕ, s₀ ≤ s → let r := κ * (s + l + 1)
    ∀ (R' : ℕ) [NeZero R'], 100 * (r + 1) ≤ R' → ∀ U' : Config (Site R' R') n → ℝ,
      IsRegularEnergy τ C c U' → IncrementMatch true τ C agr s₀ U' U' →
      ReferenceSymmetry τ U' →
    ∃ Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ,
      LocalIncrement τ C agr s l r U' Δ' ∧
      (∀ σ : Site R' R' ≃ Site R' R', TorusSymmetry σ →
        ∀ (A : Finset (Site R' R')) (y : Site R' R'),
        A ⊆ ball y l → ∀ z ∈ IncrementPairs (n := n) τ A r,
        Δ' (A.map σ.toEmbedding) (z.1 ∘ σ.symm) (z.2 ∘ σ.symm) = Δ' A z.1 z.2) ∧
      IncrementsAgree τ l r true Δ' Δ' ∧
    ∀ (R : ℕ) [NeZero R], 100 * (r + 1) ≤ R → R ≤ R' → ∀ U : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C c U → IncrementMatch true τ C agr s₀ U U →
      IncrementMatch false τ C agr s₀ U U' →
    ∃ Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ,
      LocalIncrement τ C agr s l r U Δ ∧
      IncrementsAgree τ l r true Δ Δ ∧ IncrementsAgree τ l r false Δ Δ'

/-- Time differences of a computed increment, P2:L1732–1737. The increment is a central
orientation average, which is not a field energy on one grid. -/
def CompactIncrementDifferences.Stmt : Prop :=
  ∀ C agr tmax : ℝ, 0 < C → 0 < agr → 0 < tmax → ∃ B : ℝ, 0 < B ∧
    ∀ (s : ℕ) (f g : ℝ → ℝ), ContDiffOn ℝ 3 f (Set.Ioo (-tmax) tmax) →
      (∀ t ∈ Set.Ioo (-tmax) tmax, |deriv (deriv (deriv f)) t| ≤ C) →
      (∀ t ∈ Set.Ioo (-tmax) tmax, |g t - (f t - f 0)| ≤ C * Real.exp (-agr * s)) →
    let h := Real.exp (-agr * s / 3)
    h < tmax →
      |(g h - g (-h)) / (2 * h) - deriv f 0| ≤ B * h ∧
      |(g h + g (-h) - 2 * g 0) / h ^ 2 - deriv (deriv f) 0| ≤ B * h

end
end SigmaModel
