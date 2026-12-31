module

public import Phi44.Defs.S7.Capacity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 7.6 (`l.coercive`, paper line 964): coercivity with a multiplier
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Phi44

/-- **Lemma 7.6** (`l.coercive`, paper lines 964–978, proof 920–953).

Paper: *There are absolute constants `c, C > 0` with the following property. Let the constants be as in Section 7.2, except
that `ϱ' ∈ (0, ϱ)` may be any rate, with `b` large depending on it, and let `ε_0` be small depending on `b` and `ϱ'`. Let
`ν ∈ [1/2, 2]` and `t ∈ (0, 1]`, let `S` be a real symmetric convolution with (e.matrices) `|S - C_m⁻¹(ν, t)| ≤ ε_0 ⟦1⟧_{ϱ'}`,
and let `D` satisfy `e.curv` with a weight `w`. Then for every multiplier `ρ` and every `f`,
`⟨ρf, (S + T*T + D)ρ⁻¹f⟩ ≥ c⟨f, (-Δ + b⁻²)f⟩ + ½⟨f, (D - δΔ_w)f⟩`. The columns `v_y` of `(S + T*T + D)⁻¹T*` satisfy
`b⁻¹|e^{c₀|·-by|/b} v_y|_2 + |e^{c₀|·-by|/b} v_y|_4 + b^ζ |e^{c₀|·-by|/b} v_y|_∞ ≤ C`.*

Order of the constants: `c, C` are universal (`c = c_*/16`, lines 988, 1006; `C` from the Sobolev constant and `c`), so they come
first; then `c₀`, `ϱ`, `κ = γ/δ`, `δ`, `Λ`, `ζ` (small depending on `ϱ`, `Λ`), any `ϱ' ∈ (0, ϱ)`, `b` large depending on all
these, `ε_0` small depending on `b`, `ϱ'` (lines 803–808, 965, 1006). `θ`, `Λ'`, `ς` play no role.

Form of the Lean statement.
* The level is `m < M` (the matrix `T*T` occurs): side `b N'`, `N'` even.
* Additional hypothesis: `D` is symmetric. In the paper `D = H''(φ) - H''(0)` (line 1259, 1460) or `H''(z) - H''(0)`, a
  difference of Hessians of a smooth function, so symmetric; the proof uses `e.conj` (line 688), which is stated for real
  symmetric matrices.
* The three norms of the columns are bounded separately (equivalent up to the factor `3`), and the `ℓ²`, `ℓ⁴` bounds are
  written without roots: `∑ (e^{…}v_y)² ≤ C b²` and `∑ (e^{…}v_y)⁴ ≤ C` (equivalent with `C` replaced by `√C`, `C^{1/4}`).
* `ρ⁻¹f` is the field `f/ρ`. The first claim with `ρ = 1` shows that `S + T*T + D` is invertible, so the columns are those of
  the true inverse. -/
def CoercivityWithMultiplier.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ ϱ' ∈ Set.Ioo (0 : ℝ) ϱ, ∀ᶠ (b : ℕ) in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ S : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ, S.IsSymm → IsConvolution S →
    (∀ x y, |S x y - (refCov b m (b * N') ν t)⁻¹ x y| ≤ ε₀ * env ϱ' 1 ![x, y]) →
    ∀ (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) (w : TorusField (b * N')),
      D.IsSymm → IsWeight w → CurvatureBounds (κ * δ) δ Λ ϱ D w →
      (∀ ρ : TorusField (b * N'), IsMultiplier b c₀ ζ ρ → ∀ f : TorusField (b * N'),
        c * (f ⬝ᵥ ((-laplacian (b * N') +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)) *ᵥ f)) +
          (1 / 2) * (f ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((S + (blockAvg b N')ᵀ * blockAvg b N' + D) *ᵥ fun x => f x / ρ x)) ∧
      ∀ y : TorusSite N',
        ∑ x, (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * columnMatrix b S D x y) ^ 2 ≤ C * (b : ℝ) ^ 2 ∧
        ∑ x, (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * columnMatrix b S D x y) ^ 4 ≤ C ∧
        ∀ x, (b : ℝ) ^ ζ * (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * |columnMatrix b S D x y|) ≤ C

end Phi44
