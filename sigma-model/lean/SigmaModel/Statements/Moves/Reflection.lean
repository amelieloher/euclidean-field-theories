module

public import SigmaModel.Defs.Moves.Reflection

/-!
# u.cpt.reflected-energy, u.cpt.boundary-energy (P2:L1186–1239)

Quantitative subtraction, including the cut and wrapped squares. Constants for
the boundary term are independent of the large square side and torus side.
-/

@[expose] public section

open SigmaModel.Compact
namespace SigmaModel

def CompactRemainderAgreement.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c Cstar csp agr : ℝ,
    0 < C → 0 < c → 0 < Cstar → 0 < csp → 0 < agr →
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧
    ∀ (R s₀ : ℕ) [NeZero R], 3 ≤ R → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
      IncrementMatch true τ C agr s₀ U U →
      IncrementMatch true τ D η (2 * s₀ + 4) (remainder K U) (remainder K U)

/-- Signed cancellation for changes in the interior. P2:L1190–1209. -/
def CompactReflectedIsolate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C rate : ℝ, 0 < C → 0 < rate →
    ∃ D : ℝ, 0 < D ∧
    ∀ (R m s s₀ : ℕ) [NeZero R], 2 ≤ m → 100 * m ≤ R → s₀ ≤ s →
    ∀ τ : ℝ, 0 < τ → ∀ G : Config (Site R R) n → ℝ,
      IncrementMatch true τ C rate s₀ G G →
    ∀ (a : Site R R) (A : Finset (Site R R))
      (q q' : Config (Site R R) n),
      A ⊆ squareCore a m (s + 3) → q ∈ chart τ → q' ∈ chart τ →
      (∀ x ∉ A, q x = q' x) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |reflectedEnergy G q' a m t - reflectedEnergy G q a m t - (G q' - G q)| ≤
        D * A.card * Real.exp (-rate * s)

/-- The contraction of reflected fields, with cancellation away from the
double rectangle. P2:L1212–1221, L1224. -/
def CompactReflectedMagnitude.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c : ℝ, 0 < C → 0 < c →
    ∃ D : ℝ, 0 < D ∧
    ∀ (R m : ℕ) [NeZero R], 2 ≤ m → 100 * m ≤ R →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ G : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C c G →
    ∀ (a : Site R R) (q : Config (Site R R) n), q ∈ chart (τ / 8) →
      |reflectedEnergy G q a m 1| ≤ D * (m : ℝ) ^ 3 ∧
      |centeredReflection G q a m| ≤ D * (m : ℝ) ^ 3

/-- The quartic version uses the same signed functional for the remainder.
P2:L1218–1222. -/
def CompactReflectedQuartic.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c Cstar csp : ℝ,
    0 < C → 0 < c → 0 < Cstar → 0 < csp →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ (R m : ℕ) [NeZero R], 2 ≤ m → 100 * m ≤ R →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
    ∀ (a : Site R R) (q : Config (Site R R) n) (u : ℝ),
      q ∈ chart (τ / 8) → 0 ≤ u →
      (∀ e : Bond R, e.1 ∈ square a (m + 1) → e.tip ∈ square a (m + 1) →
        chord q e ≤ u) →
      |reflectedEnergy (remainder K U) q a m 1| ≤
        D * ((m : ℝ) ^ 3 * u ^ 4 + Real.exp (-η * m))

/-- Boundary-strip bound, including when a move meets a corner or the cut.
A ball that is not inside the core meets the original square only in a
bounded-width strip along at least one edge. P2:L1226–1239. -/
def CompactReflectedBoundary.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ (k w s₀ : ℕ), ∃ D : ℝ, 0 < D ∧
    ∀ (R m : ℕ) [NeZero R], 4 * (k + w + 1) ≤ m → 100 * m ≤ R →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ G : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C c G → IncrementMatch true τ C agr s₀ G G →
    ∀ (a x : Site R R) (q q' : Config (Site R R) n),
      q ∈ chart (τ / 8) → q' ∈ chart (τ / 8) →
      (∀ z ∉ ball x k, q z = q' z) →
      ¬ ball x k ⊆ squareCore a m w →
      |centeredReflection G q' a m - centeredReflection G q a m| ≤ D

end SigmaModel
