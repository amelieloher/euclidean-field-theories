module

public import SigmaModel.Defs.Moves.Selection

/-!
# u.cpt.trace, u.cpt.mass-flow (P2:L1543–1585, L1618–1640)

Separate algebraic trace identities, nonlocal quadratic/remainder estimates,
and the p-power Hessian comparison used in high-mass flows.
-/

@[expose] public section

open SigmaModel.Compact
namespace SigmaModel

def CompactPairTrace.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (q : Config (Fin 2) n) (η : Fin 2 → ℝ),
    let s := 1 - inner ℝ (q 0 : Amb n) (q 1 : Amb n)
    let g := η 0 - η 1
    let E := fun v : Config (Fin 2) n => 1 - inner ℝ (v 0 : Amb n) (v 1 : Amb n)
    flowTrace η E q =
      (n - 1 : ℝ) * (1 - s) * g ^ 2 - 2 * η 0 * η 1 * s * (n - 3 + s) ∧
    ∑ i : Fin n, (flowFirst η E q ⟨EuclideanSpace.single i 1, by simp⟩)^2 =
      s * (2 - s) * (g ^ 2 + 2 * η 0 * η 1 * s)

def CompactQuadraticTrace.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ K : Matrix (Site R R) (Site R R) ℝ,
      IsQuadratic cstar Cstar csp K →
    ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ η : Site R R → ℝ,
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      flowTrace η (spinQuadratic K) q ≤
        -a * (n - 3 : ℝ) * cutoffPower η q + D * dirichlet η +
          D * τ ^ 2 * (cutoffPower η q + dirichlet η)

def CompactRemainderTrace.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c Cstar csp : ℝ,
    0 < C → 0 < c → 0 < Cstar → 0 < csp →
    ∃ D τ₀ : ℝ, 0 < D ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
    ∀ q ∈ chart τ, ∀ η : Site R R → ℝ,
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      |flowTrace η (remainder K U) q| ≤ D * τ ^ 2 * (cutoffPower η q + dirichlet η)

/-- Curvature of the chord powers on the mass square, P2:L1618–1625.
The bound is uniform in the radius, using the ratio estimate on P₄ₗ. -/
def CompactPowerTrace.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ N : ℝ, 0 < N →
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧
    ∀ (R l : ℕ) [NeZero R], 2 ≤ l → 100 * l ≤ R →
    ∀ (y : Site R R) (q : Config (Site R R) n),
      squarePower q y (4*l) ≤ N * squarePower q y l →
    ∀ η : Site R R → ℝ,
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ ball y l, η x = 1) →
      (∀ x ∉ ball y (2*l), η x = 0) →
      (∀ e : Bond R, |η e.1 - η e.tip| ≤ 2 / (l : ℝ)) →
      let P := fun q : Config (Site R R) n => ∑ e : Bond R, chord q e ^ p
      flowTrace η P q ≤ -a * squarePower q y l + D * (l : ℝ) ^ (2 - p)

end SigmaModel
