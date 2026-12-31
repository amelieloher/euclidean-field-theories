module

public import KPZ.Statements.Sec05.Gauss

/-!
# Background statements for Section 5

Pure analysis, not statements of the paper. Both are used without comment in
Section 5. Neither is in Mathlib or among the other background statements
(`KPZ/Statements/Foundations`).
-/

@[expose] public noncomputable section

open MeasureTheory Laplacian
open scoped ENNReal

namespace KPZ.Foundations

/-- **The Feynman–Kac kernel of a smooth potential is a smooth classical solution.**
Let `V` be `C^∞` on `(ℝ²)^n` with bounded derivatives of every order, and
`κ_t(x, y) = E[exp ∫_0^t V(X_r) dr]` over the independent bridges from `(0, x_i)` to `(t, y_i)`,
so that `k_t(x,y) = ∏_i p_t(y_i - x_i) κ_t(x,y)` for
`k_t = feynmanKacKernel V 0 t`. With `κ_0 = 1`:
1. `κ` is continuous on `[0, ∞) × (ℝ²)^n × (ℝ²)^n`;
2. `κ_t(x, ·)` is `C^∞`, and each derivative is bounded on `(0, T] × (ℝ²)^n × (ℝ²)^n`,
   for every `T`;
3. `∂_t κ = ½∑_i Δ_{y_i}κ - t⁻¹(y - x)·∇_y κ + V(y)κ` for `t > 0`.

Used by
* Proposition 5.6, Steps 1 and 2 of its proof: "let `f(τ,Y) = p^w_τ(Z,Y)/p_τ(Y-Z)`, which solves
  `∂_τ f = ½Δf - τ⁻¹(Y-Z)·∇f + Vf`", the differentiation of `‖g(τ)‖_{L²(γ)}`, and
  "the norm tends to `1` at time zero and to `f(1,X)` at time one by continuity";
* Proposition 5.13, Step 2 of its proof: `G_t(X) = ∫p^w_t(Z,X) p_S(Z)^{-1} m(dZ)` "solves
  `∂_t G = ½ΔG + VG`" and is the bounded classical solution to which Lemma 5.7 is applied (sum over
  the lifts of `X`, with the Gaussian factor).

`FeynmanKacDuhamel` gives only the integral equation. -/
def FeynmanKacRegularity.Stmt : Prop :=
  ∀ (n : ℕ) (V : (Fin n → Plane) → ℝ), ContDiff ℝ (⊤ : ℕ∞) V →
    (∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ C) →
  ∃ κ : ℝ → (Fin n → Plane) → (Fin n → Plane) → ℝ,
    (∀ t, 0 < t → ∀ x y, 0 ≤ κ t x y ∧ feynmanKacKernel V 0 t x y =
      ENNReal.ofReal ((∏ i, heatKernel t (y i - x i)) * κ t x y)) ∧
    (∀ x y, κ 0 x y = 1) ∧
    ContinuousOn (fun q : ℝ × (Fin n → Plane) × (Fin n → Plane) => κ q.1 q.2.1 q.2.2)
      (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t, 0 < t → ∀ x, ContDiff ℝ (⊤ : ℕ∞) (κ t x)) ∧
    (∀ (j : ℕ) (T : ℝ), ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x y,
      ‖iteratedFDeriv ℝ j (κ t x) y‖ ≤ C) ∧
    ∀ t, 0 < t → ∀ x y, HasDerivAt (fun r => κ r x y)
      ((∑ i, Δ (fun z : Plane => κ t x (Function.update y i z)) (y i)) / 2 -
        t⁻¹ * fderiv ℝ (κ t x) y (y - x) + V y * κ t x y) t

end KPZ.Foundations
