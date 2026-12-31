module

public import SigmaModel.Defs.Compact.Tests

/-!
# x.cpt.penalty, x.cpt.noise (existence of the fixed profiles)

P2:L895–905, L1099–1101. Any positive local radii and multipliers obeying
the displayed scalar constraints admit the chosen smooth profiles.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

def CompactPassProfileExists.Stmt : Prop :=
  ∀ a b : ℝ, a < b → Nonempty (PassProfile a b)

def CompactTestParametersExist.Stmt : Prop :=
  ∀ (h k ζ τ ν T rate σ ε δ : ℝ) (rcut mesh : ℕ),
    0 < h → 0 < k → 0 < ζ → ζ ≤ 1 →
    0 < τ → τ < 1 → 0 < ν → 0 < T → 0 < rate → rate < 1 →
    0 < σ → 0 < ε → 0 < δ → 0 < mesh →
    ∃ d : Tests, d.Valid ∧
      d.h = h ∧ d.kpen = k ∧ d.ζ = ζ ∧ d.τ = τ ∧ d.ν₀ = ν ∧ d.T = T ∧
      d.rate = rate ∧ d.σ = σ ∧ d.rcut = rcut ∧ d.ε = ε ∧ d.mesh = mesh ∧ d.δ = δ

def CompactTruncationChoice.Stmt : Prop :=
  ∀ C T rate : ℝ, 0 < C → 0 < T → 0 < rate → rate < 1 →
    ∃ (rcut : ℕ) (ε : ℝ), 0 < ε ∧
      C * (∑' j : ℕ, if rcut < j then (j + 1 : ℕ) *
        Real.exp (-rate * j) else 0) + C * rate⁻¹ ^ 2 * (2 * ε) ^ p < T / 100

end SigmaModel
