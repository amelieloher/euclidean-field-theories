module

public import KPZ.Statements.Window
public import KPZ.Defs.Products
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Corollary 3.5 of the SHF paper: joining pieces

Source: `paper-shf/sections/03-junction.tex`, Section 3.5, (e.ZP), Corollary 3.5 (`c.multi`),
(e.multi).

"Let `t₀ < t₁ < … < t_m` with `m ≥ 2`, and let `Δ₀ = min_i (t_i - t_{i-1})`. On the plane, …
`𝒵_{t₀,…,t_m}(dx₀,…,dx_m) = ∏_{i=1}^m 𝒵_{t_{i-1},t_i}(x_{i-1},x_i) dx₀⋯dx_m`. For `0 < ς < Δ₀` let
`𝒵^ς_{t₀,…,t_m}` be the same product with the factor `𝒵_{t_{i-1},t_i}(x_{i-1},x_i)` replaced, for
`2 ≤ i ≤ m`, by `∫ p_ς(x' - x_{i-1}) 𝒵_{t_{i-1}+ς,t_i}(x',x_i) dx'`.

Corollary 3.5. Assume (e.window.one) with `V' ≥ 1`, on the plane. Let
`0 < ς ≤ min(2Δ₀/3, 2)`, let `f, g ∈ L²(ℝ²)`, and let `ψ` be a bounded measurable function on
`(ℝ²)^{m+1}`. For `Φ(x₀,…,x_m) = f(x₀) ψ(x₀,…,x_m) g(x_m)`,
`‖𝒵_{t₀,…,t_m}(Φ) - 𝒵^ς_{t₀,…,t_m}(Φ)‖₂ ≤ C (m-1) e^{C(t_m - t₀)} (1 + log(2/ς))^{-1/2}
‖f‖_{L²} ‖g‖_{L²} ‖ψ‖_∞`, with a constant `C` that depends only on `V'` and `ρ`. The same holds on a
torus for `f, g ∈ L²(𝕋_L)` and bounded `ψ` that is periodic in each variable, with the kernels
summed over the periods and the integrals over `𝕋_L`."

Lean form:
* Times `τ : Fin (m+1) → ℝ`; `Δ₀` is any positive lower bound of the gaps (the minimum is the
  largest one), with `ς ≤ 2Δ₀/3` and `ς ≤ 2`.
* `𝒵_{u,u'}(x,y) = (transitionKernel η d v ξ (Icc u u') u u' x y).toReal`; on the torus the
  kernel summed over the periods is `∑' β : lattice l, 𝒵_{u,u'}(x, y + β)`.
* `𝒵(Φ)` and `𝒵^ς(Φ)` are Bochner integrals over `(ℝ²)^{m+1}` (over `cell l^{m+1}` on the
  torus); the factor of the `i`-th interval (`i : Fin m`, the interval `[τ_i, τ_{i+1}]`) is
  replaced for `i ≠ 0`, which is the paper's `2 ≤ i ≤ m`.
* `‖·‖₂` is the `L²(P)` norm; the inequality is stated squared, with `‖f‖²_{L²} = ∫ f²`
  (over the cell on the torus) and `M ≥ |ψ|` in place of `‖ψ‖_∞`.
* On the torus `ψ` need not be periodic (only its values on `cell l^{m+1}` enter), and `f, g`
  are functions on `ℝ²` that are square integrable on the cell; `8 ≤ l < ∞` and `ε ≤ L` (the
  convention of paper 2, Section 4, as in `Junction.partFine`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Corollary 3.5 (`c.multi`)** of the SHF paper, on the plane. See the module docstring. -/
def Multi.partPlane.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window V' d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (m : ℕ), 2 ≤ m → ∀ (τ : Fin (m + 1) → ℝ) (Δ₀ ς : ℝ),
      0 < Δ₀ → (∀ i : Fin m, Δ₀ ≤ τ i.succ - τ i.castSucc) →
      0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
    ∀ (f g : Plane → ℝ) (ψ : (Fin (m + 1) → Plane) → ℝ) (M : ℝ),
      MemLp f 2 → MemLp g 2 → Measurable ψ → (∀ x, |ψ x| ≤ M) →
      let Z : Ω → ℝ := fun ω => ∫ x : Fin (m + 1) → Plane,
        (∏ i : Fin m, (transitionKernel η d v ξ (Set.Icc (τ i.castSucc) (τ i.succ))
            (τ i.castSucc) (τ i.succ)
          (x i.castSucc) (x i.succ) ω).toReal) *
          (f (x 0) * ψ x * g (x (Fin.last m)))
      let Zς : Ω → ℝ := fun ω => ∫ x : Fin (m + 1) → Plane,
        (∏ i : Fin m, if i.val = 0 then
            (transitionKernel η d v ξ (Set.Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
              (x i.castSucc) (x i.succ) ω).toReal
          else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
            (transitionKernel η d v ξ (Set.Icc (τ i.castSucc + ς) (τ i.succ))
                (τ i.castSucc + ς) (τ i.succ)
              (x') (x i.succ) ω).toReal) *
          (f (x 0) * ψ x * g (x (Fin.last m)))
      (∫⁻ ω, ENNReal.ofReal ((Z ω - Zς ω) ^ 2) ∂P) ≤
        ENNReal.ofReal ((C * (m - 1) * Real.exp (C * (τ (Fin.last m) - τ 0))) ^ 2 /
          (1 + Real.log (2 / ς)) * (∫ x, f x ^ 2) * (∫ x, g x ^ 2) * M ^ 2)

/-- **Corollary 3.5 (`c.multi`)** of the SHF paper, on a torus. See the module docstring. -/
def Multi.partTorus.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (m : ℕ), 2 ≤ m → ∀ (τ : Fin (m + 1) → ℝ) (Δ₀ ς : ℝ),
      0 < Δ₀ → (∀ i : Fin m, Δ₀ ≤ τ i.succ - τ i.castSucc) →
      0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
    ∀ (f g : Plane → ℝ) (ψ : (Fin (m + 1) → Plane) → ℝ) (M : ℝ),
      MemLp f 2 (volume.restrict (cell l)) → MemLp g 2 (volume.restrict (cell l)) →
      Measurable ψ → (∀ x, |ψ x| ≤ M) →
      let Z : Ω → ℝ := fun ω => ∫ x in Set.univ.pi (fun _ : Fin (m + 1) => cell l),
        (∏ i : Fin m, ∑' β : lattice l,
            (transitionKernel η d v ξ (Set.Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
              (x i.castSucc) (x i.succ + β) ω).toReal) *
          (f (x 0) * ψ x * g (x (Fin.last m)))
      let Zς : Ω → ℝ := fun ω => ∫ x in Set.univ.pi (fun _ : Fin (m + 1) => cell l),
        (∏ i : Fin m, if i.val = 0 then
            ∑' β : lattice l,
              (transitionKernel η d v ξ (Set.Icc (τ i.castSucc) (τ i.succ))
                  (τ i.castSucc) (τ i.succ)
                (x i.castSucc) (x i.succ + β) ω).toReal
          else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) * ∑' β : lattice l,
            (transitionKernel η d v ξ (Set.Icc (τ i.castSucc + ς) (τ i.succ))
                (τ i.castSucc + ς) (τ i.succ)
              (x') (x i.succ + β) ω).toReal) *
          (f (x 0) * ψ x * g (x (Fin.last m)))
      (∫⁻ ω, ENNReal.ofReal ((Z ω - Zς ω) ^ 2) ∂P) ≤
        ENNReal.ofReal ((C * (m - 1) * Real.exp (C * (τ (Fin.last m) - τ 0))) ^ 2 /
          (1 + Real.log (2 / ς)) * (∫ x in cell l, f x ^ 2) * (∫ x in cell l, g x ^ 2) * M ^ 2)

end KPZ.SHF
