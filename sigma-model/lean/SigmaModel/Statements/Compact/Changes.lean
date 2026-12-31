module

public import SigmaModel.Defs.Compact.Energy

/-!
# l.cpt.changes/increment (P2:L1174–1181, L1186–1222)

Both endpoints may lie in different components. The reflection/subtraction
proof is required, and the count and boundary strip estimates are separate.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

def CompactEnergyIncrement.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c Cstar csp agr : ℝ,
    0 < C → 0 < c → 0 < Cstar → 0 < csp → 0 < agr →
    ∃ B η τ₀ : ℝ, 0 < B ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ M : ℝ, 0 < M → ∃ B' : ℝ, 0 < B' ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ s₀ R : ℕ, ∀ [NeZero R],
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
      IncrementMatch true τ C agr s₀ U U →
    ∀ (l : ℕ), 2 ≤ l → 2000 * (l + s₀ + 1) ≤ R →
    ∀ (x : Site R R) (q q' : Config (Site R R) n),
      q ∈ chart (τ / 8) → q' ∈ chart (τ / 8) →
      (∀ y ∉ ball x (3 * l), q y = q' y) →
      |U q' - U q| + |remainder K U q' - remainder K U q| ≤
        B * ((l + s₀ + 1 : ℕ) : ℝ) ^ 3 ∧
      (2 * s₀ + 4 ≤ l → ∀ u : ℝ, 0 ≤ u →
        (∀ e : Bond R, e.1 ∈ ball x (12 * l) → e.tip ∈ ball x (12 * l) →
          chord q e ≤ M * u ∧ chord q' e ≤ M * u) →
        |remainder K U q' - remainder K U q| ≤
          B' * ((l : ℝ) ^ 3 * u ^ 4 + Real.exp (-η * l)))

end SigmaModel
