module

public import Phi44.Defs.S7.Admissible
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.4 (`p.convex`, paper line 869): bounds at every field
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Phi44

/-- **Proposition 7.4** (`p.convex`, paper lines 869–881, proof 823–834).

Paper: *There are absolute constants `c, C > 0` and a constant `C(b)` with the following property. Let `H` be admissible of
size `ε` at level `m`, with `ν` and `t` as in (i), and let `a ≥ 0` satisfy `|H''(0) - C_m⁻¹(ν, t)| ≤ a ⟦1⟧_{ϱ'}`. Then at every
`φ` and for all sites `x, y`: (S1) `c(-Δ + t) - Ca ≤ H''(φ) ≤ C`, `H''(φ) - H''(0) ≥ (c/2)Δ`, and
`|H''(φ)(x,y)| ≤ C e^{-ϱ'|x-y|/2}`. If `m < M`, then `H''(φ) + T*T ≥ c(-Δ + b⁻²)` whenever `Ca ≤ c b⁻²`.
(S2) `|∂³H(φ)| ≤ ε ⟦1⟧_{ϱ'}`, `|∂⁴H(φ)| ≤ C(b) ε² ⟦1⟧_{ϱ'}` and `|∂⁵H(φ)| ≤ C ε^{5/2} ⟦1⟧_{ϱ'}`. With the growing factor,
`|∂^k H(φ)| ≤ C(b) ε² ⟦1⟧_{ϱ'}(·; φ)` for `k ∈ {3, 4, 5}`.*

Order of the constants (lines 801–805): the constants of Section 7.2 are chosen in the order `ϱ`, `γ/δ = κ`, `δ`, `Λ`, `ϱ'`,
`b`, `θ`, `Λ'`, `ς` (here `c₀`, `ζ` play no role), each for all sufficiently small (large) values depending on those before
(`∀ᶠ`); the proof uses `δ C_ϱ ≤ c_*/64` (line 889). `c` is universal (`c = c_*/8`, line 889). The "absolute" `C` depends only
on constants chosen before `b` (it depends on `ϱ'`, `Λ`, `ϱ`), so it is chosen after `ϱ'` and before `b`. `C(b)` depends on `b`
and on the constants chosen after it (`|∂⁴H(φ)| ≤ (ς² + Λ')ε²`, line 893, with `Λ'` a function of `b`), so it is chosen after
`ς`.

Form of the Lean statement.
* "with `ν` and `t` as in (i)": we allow any `ν ∈ [1/2, 2]` and `t ∈ (0, θ]` (not only a witness of clause (i)); the proof
  uses only these ranges and `a` (it bounds `H''(φ) ≤ C` with the witness of (i)). This is stronger.
* `-Ca` and `C` in (S1) are the multiples `Ca·I`, `C·I` of the identity; inequalities of matrices are `FormLE`.
* `m < M` is the second conjunct, on the torus of side `b N'` (`N'` even).
* `ε^{5/2} = ε²√ε`. -/
def BoundsAtEveryField.Stmt : Prop :=
  ∃ c > (0 : ℝ),
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∃ Cb > (0 : ℝ),
    (∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (ε : ℝ) (H : TorusField N → ℝ),
      IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m N ε H →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) θ, ∀ a : ℝ, 0 ≤ a →
      (∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env ϱ' 1 ![x, y]) →
      ∀ φ : TorusField N,
        -- (S1)
        FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
          (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ) ∧
        FormLE (hessian H φ) (C • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) ∧
        FormLE ((c / 2) • laplacian N) (hessian H φ - hessian H 0) ∧
        (∀ x y, |hessian H φ x y| ≤ C * Real.exp (-ϱ' * torusDist x y / 2)) ∧
        -- (S2)
        (∀ xs : Fin 3 → TorusSite N, |derivEntry 3 H φ xs| ≤ ε * env ϱ' 1 xs) ∧
        (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H φ xs| ≤ Cb * ε ^ 2 * env ϱ' 1 xs) ∧
        (∀ xs : Fin 5 → TorusSite N, |derivEntry 5 H φ xs| ≤ C * (ε ^ 2 * √ε) * env ϱ' 1 xs) ∧
        (∀ xs : Fin 3 → TorusSite N, |derivEntry 3 H φ xs| ≤ Cb * ε ^ 2 * envGrowth ϱ' 1 xs φ) ∧
        (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H φ xs| ≤ Cb * ε ^ 2 * envGrowth ϱ' 1 xs φ) ∧
        (∀ xs : Fin 5 → TorusSite N, |derivEntry 5 H φ xs| ≤ Cb * ε ^ 2 * envGrowth ϱ' 1 xs φ)) ∧
    -- (S1), last bound, `m < M`
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε : ℝ) (H : TorusField (b * N') → ℝ),
      IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) θ, ∀ a : ℝ, 0 ≤ a →
      (∀ x y, |hessian H 0 x y - (refCov b m (b * N') ν t)⁻¹ x y| ≤ a * env ϱ' 1 ![x, y]) →
      C * a ≤ c * ((b : ℝ) ^ 2)⁻¹ →
      ∀ φ : TorusField (b * N'),
        FormLE (c • (-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)))
          (hessian H φ + (blockAvg b N')ᵀ * blockAvg b N')

end Phi44
