module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Coercivity of a mixture with a multiplier (`e.mixcoer`, paper line 1261)
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Phi44

/-- **`e.mixcoer`** (paper, lines 1259–1265, first part of the proof of Proposition 7.9; also line 1236: "By (S1) every mixture satisfies
`V'' + T*T ≥ c(-Δ + b⁻²)` if its energies have size at most `ε_0(b)`", which is the case `ρ = 1`). Intermediate statement: the
proofs of Propositions 7.9 and 7.10 both use it.

Paper: *averaging gives for every multiplier `ρ` and every `φ`: `⟨ρf, V̄''(φ)ρ⁻¹f⟩ ≥ c N(f)`, `N(f) = ⟨f, (-Δ + b⁻²)f⟩`*, where
`V̄(φ) = V(φ) + ½|Tφ - φ'|²`, so that `V̄'' = V'' + T*T`.

The first conclusion, that `V` is smooth with bounded derivatives from order two on, holds for every mixture by Definition 7.3 and
makes the background statements of `HelfferSjostrand.lean` applicable.

Order of the constants: that of `CoercivityWithMultiplier.Stmt`, which is applied to each energy; `c` is universal. `ε₀` depends on `b`
(and on the constants chosen before it) and not on `θ`, `Λ'`, `ς` (line 1244), so these come after it, with any values. -/
def MixtureCoercivity.Stmt : Prop :=
  ∃ c > (0 : ℝ),
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V →
      HasBoundedHigherDerivs V ∧
      ∀ ρ : TorusField (b * N'), IsMultiplier b c₀ ζ ρ → ∀ φ f : TorusField (b * N'),
        c * (f ⬝ᵥ ((-laplacian (b * N') +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((hessian V φ + (blockAvg b N')ᵀ * blockAvg b N') *ᵥ fun x => f x / ρ x)

end Phi44
