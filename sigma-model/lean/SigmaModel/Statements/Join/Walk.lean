module

public import SigmaModel.Defs.Join.Variation

/-!
# Lemma B (replacement for P2:L4162–4171)
Finite greedy selection; remaining time is indexed discretely. A uniform
strict margin avoids the issue of the energy along the short intervening arcs.
-/

@[expose] public section

namespace SigmaModel

/-- Lemma B. The six possible moves are indexed by Fin 6. The potential at
index j corresponds to remaining time t - j ε²/6. The loss d corresponds
to ω ε². No measure or path selection is needed. -/
def JoinGreedyWalk.Stmt : Prop :=
  ∀ (M : Type) (N : ℕ) (Θ : ℕ → M → ℝ) (S : Fin 6 → M → M)
    (q₀ : M) (d h : ℝ), 0 ≤ d →
    Θ 0 q₀ + N * d < h →
    (∀ j < N, ∀ q : M, Θ j q ≤ h →
      (∑ a : Fin 6, Θ (j + 1) (S a q)) / 6 ≤ Θ j q + d) →
    ∃ q : ℕ → M, q 0 = q₀ ∧
      (∀ j < N, ∃ a : Fin 6, q (j + 1) = S a (q j)) ∧
      ∀ j ≤ N, Θ j (q j) ≤ Θ 0 q₀ + j * d ∧ Θ j (q j) < h

end SigmaModel
