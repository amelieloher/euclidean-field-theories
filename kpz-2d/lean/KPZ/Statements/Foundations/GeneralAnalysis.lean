module

public import KPZ.Defs.Semigroup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Background statements: analysis

General facts of real analysis that several proofs of Sections 5 and 8 use and that Mathlib does
not have. Each is a proposition `<Name>.Stmt`; its proof is a theorem of exactly this type.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Semiconvex functions on a cube.** If `f + ½|·|²` is convex on `ℝ^n` and `|w - c|_∞ ≤ ρ`, then
with `M` the maximum of `f` at the `2^n` vertices `c + ρε`, `ε ∈ {±1}^n`:
`f(w) ≤ M + nρ²/2` and `f(w) ≥ 2f(c) - M - nρ²`.

Used ("convexity at the vertices") in Step 2 of the proof of Lemma 8.11 (`n = 2, 4`, `ρ = 1`),
in the proof of Lemma 9.3 ((9.3), unit squares, `ρ = ½`) and in Step 2 of the proof of
Lemma 9.13. Pairs of points of the plane enter through the linear isometry
`Plane × Plane ≃ ℝ⁴` of coordinates. -/
def SemiconvexCube.Stmt : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ Set.univ (fun w => f w + (∑ i, w i ^ 2) / 2) →
    ∀ (ρ : ℝ), 0 ≤ ρ → ∀ c w : Fin n → ℝ, (∀ i, |w i - c i| ≤ ρ) →
      let M : ℝ := ⨆ ε : Fin n → Bool, f (fun i => c i + if ε i then ρ else -ρ)
      f w ≤ M + n * ρ ^ 2 / 2 ∧ 2 * f c - M - n * ρ ^ 2 ≤ f w

/-- **Laplace transforms are log-convex** (Hölder). If `g(·, y)` is convex for every `y`, then
`x ↦ ∫ e^{g(x,y)} dμ(y)` is log-convex: its value at `(1-t)x₀ + t x₁` is at most
`(∫ e^{g(x₀,·)})^{1-t} (∫ e^{g(x₁,·)})^t`. In `[0, ∞]`, no integrability needed.

Used in Steps 2 and 3 of the proof of Lemma 8.2 (Step 2: "the path integral is finite everywhere
and its logarithm is convex by Hölder's inequality"; Step 3, the denominator) and in Step 4 of
the proof of Lemma 8.11 ("`F_1(H_t, y) + ½|y|²` is convex … being the logarithm of an integral of
exponentials of affine functions"); also in the proof of `TwoEndedConvex`. -/
def LaplaceLogConvex.Stmt : Prop :=
  ∀ (E Y : Type) [AddCommGroup E] [Module ℝ E] [MeasurableSpace Y] (μ : Measure Y)
    (g : E → Y → ℝ), (∀ x, Measurable (g x)) →
    (∀ y, ConvexOn ℝ Set.univ (fun x => g x y)) →
    ∀ (x₀ x₁ : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (g ((1 - t) • x₀ + t • x₁) y)) ∂μ ≤
        (∫⁻ y, ENNReal.ofReal (Real.exp (g x₀ y)) ∂μ) ^ (1 - t) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (g x₁ y)) ∂μ) ^ t

/-- **A form bound controls the Feynman–Kac semigroup.** Let `V` be bounded and measurable on
`(ℝ²)^n` with `∫ V f² ≤ Λ ∫ f² + ½ ∫ |∇f|²` for all `f ∈ C_c^∞`. Then for every drift `α` and
`t > 0` the kernel `k_t = feynmanKacKernel V α t` of `e^{t(∑_i (½Δ_{x_i} + α_i·∇_{x_i}) + V)}` has
norm at most `e^{Λt}` on `L²`: `∫ (∫ k_t(x,y) g(y) dy)² dx ≤ e^{2Λt} ∫ g²` for measurable
`g ≥ 0` (and so for signed `g`, since `k_t ≥ 0`).

Used in Step 3 of the proof of Lemma 8.4 ("the potential `vB*B` is bounded as a form by
`R_λ^{-1}`. The drifts are skew-adjoint, so the real part of the generator is at most `λ`, giving
the norm bound"), and in Step 4 through the semigroup law of `FeynmanKacKernelLaws`. -/
def FeynmanKacFormBound.Stmt : Prop :=
  ∀ (n : ℕ) (V : (Fin n → Plane) → ℝ), Measurable V → (∃ K : ℝ, ∀ x, |V x| ≤ K) →
  ∀ Λ : ℝ,
    (∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ c : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single c (1 : ℝ)))) ^ 2) / 2) →
  ∀ (α : Fin n → Plane) (t : ℝ), 0 < t →
  ∀ g : (Fin n → Plane) → ℝ≥0∞, Measurable g →
    ∫⁻ x, (∫⁻ y, feynmanKacKernel V α t x y * g y) ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * Λ * t)) * ∫⁻ y, g y ^ 2

end KPZ.Foundations
