module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 7.8 (`l.contract`, paper line 1191): contraction with the columns
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Phi44

/-- **Lemma 7.8** (`l.contract`, paper lines 1190–1204, proof 1146–1162).

Paper: *Let `k ∈ {2, 4, 5}`, `σ ∈ {½, 1}` and `C̄ ≥ 1`. Let `S`, `D`, `w`, `v_y`, `w̄` and the constants be as in Proposition 7.7, with `ϱ'` small
depending on `k` and `b` large depending also on `C̄`. Let `z'` and `z` be fields at levels `m + 1` and `m` with
`|z(u)| ≤ C̄(1 + b^{-ζ} ∑_y e^{-c₀|u-by|/b}|z'(y)|)`, and let `F` be a tensor at level `m` with `k` indices and `|F| ≤ ⟦w^σ⟧_{ϱ'}(·; z)`. There is `C`
depending only on `ϱ'`, `k` and `C̄` such that (e.contract) `|F[v_{y_1}, …, v_{y_k}]| ≤ C b^{-2ζ} ⟦w̄^σ⟧_{4ϱ'}(y_1, …, y_k; z')` if `(k, σ) = (4, 1)` or
`k = 5`, and `|F[v_{y_1}, v_{y_2}]| ≤ C b ⟦√w̄⟧_{4ϱ'}(y_1, y_2; z')` if `(k, σ) = (2, ½)`.*

Order of the constants: `c₀, ϱ, κ = γ/δ, δ, Λ, ζ` as in Section 7.2; then the rate of the lemma, called `r` here, any rate with
`16k²r ≤ ϱ` (lines 813 and 1223, for "`ϱ'` small depending on `k`"); `C̄`; `C`; `b` large; `θ` small (as in
`WeightRenewal.Stmt`); `ε₀` small depending on `b` and `r`. Proposition 7.7 and Lemma 7.6 are applied at the rates `r` and `r/2`, so the `ε₀` here
is at most both of theirs; the hypothesis on `S` at the rate `r` gives the one at `r/2`, as the bracket grows when the rate decreases. The rate is not tied to the `ϱ'` of the class: Proposition 7.14 uses the lemma at its rate `r'`.

Form of the Lean statement. `S`, `D`, `w` are as in `WeightRenewal.Stmt` (with `D` symmetric, which is automatic in the paper);
`F[v_{y_1}, …, v_{y_k}]` is `contract` with the matrix `columnMatrix b S D` at every index; `w^{1/2}` is written `√w`. The four
cases `(4, 1)`, `(5, 1)`, `(5, ½)`, `(2, ½)` are four conclusions.

Added to the conclusion: the infimum in `capacityWeight` is attained (`CapacityAttained`, so that `w̄` is the
minimum of e.cap; `CapacityNormalization.Stmt`, as `e.curv` gives `D - δΔ_w ≥ γw ≥ 0`), and `S + T*T + D` is invertible, so that
`columnMatrix` reads a true inverse (it is positive definite by `WeightRenewal.Stmt`, at the rate `r < ϱ`). -/
def ColumnContraction.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ k : ℕ, k = 2 ∨ k = 4 ∨ k = 5 → ∀ r > (0 : ℝ), 16 * (k : ℝ) ^ 2 * r ≤ ϱ →
  ∀ Cbar : ℝ, 1 ≤ Cbar → ∃ C > (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2),
    ∀ S : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ, S.IsSymm → IsConvolution S →
    (∀ x y, |S x y - (refCov b m (b * N') ν t)⁻¹ x y| ≤ ε₀ * env r 1 ![x, y]) →
    ∀ (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) (w : TorusField (b * N')),
      D.IsSymm → IsWeight w → CurvatureBounds (κ * δ) δ Λ ϱ D w →
      ∀ (z' : TorusField N') (z : TorusField (b * N')),
        (∀ u, |z u| ≤ Cbar * (1 + (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist u (scaleSite b y) / b) * |z' y|)) →
        CapacityAttained b ϱ δ D w ∧ IsUnit (S + (blockAvg b N')ᵀ * blockAvg b N' + D).det ∧
        ∀ F : (Fin k → TorusSite (b * N')) → ℝ,
          -- `σ = 1`, `k = 4` or `k = 5`
          (k ≠ 2 → (∀ xs, |F xs| ≤ envGrowth r w xs z) → ∀ y : Fin k → TorusSite N',
            |contract (fun _ => columnMatrix b S D) F y| ≤
              C * (b : ℝ) ^ (-2 * ζ) * envGrowth (4 * r) (capacityWeight b ϱ δ D w) y z') ∧
          -- `σ = 1/2`, `k = 5`
          (k = 5 → (∀ xs, |F xs| ≤ envGrowth r (fun x => √(w x)) xs z) → ∀ y : Fin k → TorusSite N',
            |contract (fun _ => columnMatrix b S D) F y| ≤
              C * (b : ℝ) ^ (-2 * ζ) * envGrowth (4 * r) (fun x => √(capacityWeight b ϱ δ D w x)) y z') ∧
          -- `σ = 1/2`, `k = 2`
          (k = 2 → (∀ xs, |F xs| ≤ envGrowth r (fun x => √(w x)) xs z) → ∀ y : Fin k → TorusSite N',
            |contract (fun _ => columnMatrix b S D) F y| ≤
              C * b * envGrowth (4 * r) (fun x => √(capacityWeight b ϱ δ D w x)) y z')

end Phi44
