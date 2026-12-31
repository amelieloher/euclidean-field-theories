module

public import SigmaModel.Defs.Join.Cutoff
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# L1 (P2:L4167–4169 replaced)
Finite-shell logarithmic cutoff estimate, including its zero-cutoff boundary
sites. All sums include the adjacent layer, even when the torus wraps.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- L1, time weight including the χ=0 branch. -/
def JoinTimeWeight.Stmt : Prop :=
  ∀ χ T : ℝ, 0 ≤ T →
    0 ≤ joinTimeWeight χ T ∧ joinTimeWeight χ T ≤ T ∧
    (χ ≠ 0 → joinTimeWeight χ T ≤ (χ ^ 2)⁻¹) ∧
    joinTimeWeight χ 0 = 0 ∧
    deriv (joinTimeWeight χ) T = 1 - χ ^ 2 * joinTimeWeight χ T

/-- L1–L4, the box radius and shell counting on every legal lift. -/
def JoinBoxShells.Stmt : Prop :=
  ∀ p r : ℕ, JoinFits p r → ∀ o : Site p p,
    (∀ x, x ∈ ball o r ↔ joinRadius o x ≤ r) ∧
    (ball o r).card = (2 * r + 1) ^ 2 ∧
    (1 ≤ r → (joinRing o r).card = 8 * r) ∧
    ∀ x i, joinRadius o (x + step p p i) ≤ joinRadius o x + 1 ∧
      joinRadius o x ≤ joinRadius o (x + step p p i) + 1

/-- L1, the estimate is uniform in the period and centre. -/
def JoinLogCutoff.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a r : ℕ, 2 ≤ a → a < r →
    ∀ p : ℕ, JoinFits p (joinCutoffOuter r) → ∀ o : Site p p,
      let χ := joinCutoff o a r
      let b := joinCutoffOuter r
      let Λ := Real.log ((r : ℝ) / a)
      (∀ x, χ x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ joinRing o r, χ x = 1) ∧
      (∀ x ∉ joinAnnulus o a b, χ x = 0) ∧
      (∀ x ∉ ball o b, joinCutoffCost χ x = 0) ∧
      ∀ T : ℝ, 0 ≤ T →
        ∑ x ∈ ball o b, joinCutoffCost χ x * joinTimeWeight (χ x) T ≤
          C * (Real.sqrt T / Λ + T / Λ ^ 2)

end SigmaModel
