module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.10 (`p.inverse`, paper line 1288): the derivative of a conditional expectation
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology ENNReal

namespace Phi44

/-- **Proposition 7.10** (`p.inverse`, paper lines 1287–1299, proof 1239–1253).

Paper: *Let `V` and `φ'` be as in Proposition 7.9, and let `‖·‖_p` be the norm of `L^p` of the law given `φ'`. With an absolute
constant `C`, for all sites `x` and `y`, (e.onesite) `‖𝒥_V(x, y)‖_2 ≤ C b^{-ζ} e^{-c₀|x-by|/b}`. Let `k ∈ {1, 2}` and `p ∈ [1, ∞]`. For
every tensor field `F` with `k` indices whose entries lie in `L² ∩ L^p`, and all `x_1, …, x_k`, (e.inverse)
`‖(ℋ_V⁻¹F)(x_1, …, x_k)‖_p ≤ C b² ∑_{x_1', …, x_k'} exp(-(c₀/b) ∑_j |x_j - x_j'|) ‖F(x_1', …, x_k')‖_p`.*

Order of the constants: as in `ConditionalLawBounds.Stmt`. The `ε₀` of the two statements need not be the same number; both hold for
all small `ε₀`, so a common one exists.

Form of the Lean statement.
* `𝒥_V` at `φ'` is any `J` with `IsTransfer b V φ' J`, and `ℋ_V⁻¹F` any `u` with `IsHSInverse (conditionalPotential b V φ') F u`; both exist
  and are unique (`TransferMatrix.ExistsUnique.Stmt`, `HSInverse.ExistsUnique.Stmt`).
* The normaliser of the law is finite and positive (`HasGibbsDensity`, asserted).
* `ℋ_V⁻¹F` is defined for `F` in `L²` (`IsHSInverse` contains this); the hypothesis `F ∈ L² ∩ L^p` is the paper's.
* `‖·‖_p` is Mathlib's `eLpNorm`, with values in `[0, ∞]`, so no bound is a junk value (it is `∞` for a function that is not
  measurable). -/
def TransferBounds.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → ∀ φ' : TorusField N',
      HasGibbsDensity (conditionalPotential b V φ') ∧
      -- e.onesite
      (∀ J, IsTransfer b V φ' J → ∀ (x : TorusSite (b * N')) (y : TorusSite N'),
        eLpNorm (fun φ => J φ x y) 2 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C * (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b))) ∧
      -- e.inverse
      ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ F u : TorusField (b * N') → (Fin k → TorusSite (b * N')) → ℝ,
        (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V φ')) →
        (∀ I, MemLp (fun φ => F φ I) p (conditionalLaw b V φ')) →
        IsHSInverse (conditionalPotential b V φ') F u → ∀ I : Fin k → TorusSite (b * N'),
          eLpNorm (fun φ => u φ I) p (conditionalLaw b V φ') ≤
            ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin k → TorusSite (b * N'),
              ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j, torusDist (I j) (I' j))) *
                eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ')

end Phi44
