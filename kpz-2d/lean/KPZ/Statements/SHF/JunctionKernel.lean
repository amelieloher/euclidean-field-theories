module

public import KPZ.Statements.Window
public import KPZ.Defs.Sec08

/-!
# Lemma 3.2 of the SHF paper: the kernel minus the free kernel

Source: `paper-shf/sections/03-junction.tex`, Section 3.2, Lemma 3.2 (`l.kernel`), (e.kernel).

"Assume (e.window.one) with `V' ≥ 1`, on the plane or on a torus. There are `c₀ ∈ (0,1)` and `C`
such that for `0 < a ≤ 1` with `ε < c₀ √a` and all `α, x ∈ ℝ²`
`‖k^α_a(x,·) - k^{0,α}_a(x,·)‖_{L²} ≤ C ℓ_a(x) / (√a (1 + log(1/a)))`,
`‖k^α_a(x,·) - k^{0,α}_a(x,·)‖_{L¹} ≤ C ℓ_a(x) / (1 + log(1/a))`.
On the torus the first bound also holds for the two kernels of the plane with the periodic
potential, not summed over the periods, with the norm of `L²(ℝ²)`."

Here `k^α_a` is the kernel of `e^{a(Δ + α·∇ + w)}` and `k^{0,α}_a(x,y) = p_{2a}(y - x - aα)` that of
`e^{a(Δ + α·∇)}`; on the torus both are summed over the periods in the second variable and norms
are over `𝕋_L`.

Lean form (as `Moments.partKernel`, Lemma 8.4 of the combined paper):
* `k^α_a = relativeKernel η d v l α a` (the kernel of the plane with the periodic potential
  `w^l`, in `[0, ∞]`); `k^{0,α}_a(x, y) = p_{2a}(y - x - aα)` is
  `ENNReal.ofReal (heatKernel (2 * a) (y - x - a • α))`. Since `k ≥ k⁰` (Feynman–Kac, `w ≥ 0`),
  the difference is the truncated subtraction of `[0, ∞]`.
* `l : ℝ≥0∞` with `8 ≤ l` (the paper's `L ≥ 8`, Section 2); `l = ⊤` is the plane, where the sum
  over `lattice ⊤ = {0}` is the kernel itself.
* The three conclusions: the `L²(𝕋_L)` bound of the kernels summed over the periods (squared);
  the `L¹` bound, stated over `ℝ²` for the kernel not summed (for a nonnegative function this is the
  `L¹(𝕋_L)` norm of the sum over the periods); the `L²(ℝ²)` bound of the kernels not summed
  (squared), the last sentence of the lemma.
* `ε ≤ L` (a convention of the cited paper, used by `Moments.partKernel`) is automatic here:
  `ε < c₀ √a < 1 < 8 ≤ L`.
* `c₀` and `C` depend on `V'` and on the mollifier `η` only, and are chosen before
  `ε, v, L, a, α, x`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Lemma 3.2 (`l.kernel`)** of the SHF paper (`03-junction.tex`, Section 3.2): the kernel of
`e^{a(Δ + α·∇ + w)}` minus the free kernel is of the order `ℓ_a(x)/(1 + log(1/a))` in `L¹` and
`ℓ_a(x)/(√a(1 + log(1/a)))` in `L²`, for `ε < c₀√a`, uniformly in `α`, `x`, `ε` and the side.
See the module docstring for the form. -/
def KernelDiff.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < C ∧
  ∀ d v : ℝ, Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l →
  ∀ a : ℝ, 0 < a → a ≤ 1 → d < c₀ * Real.sqrt a →
  ∀ α x : Plane,
    let δ : Plane → ℝ≥0∞ := fun y =>
      relativeKernel η d v l α a x y - ENNReal.ofReal (heatKernel (2 * a) (y - x - a • α))
    (∫⁻ y in cell l, (∑' β : lattice l, δ (y + β)) ^ 2) ≤
        ENNReal.ofReal ((C * logProfile d l a x / (Real.sqrt a * (1 + Real.log (1 / a)))) ^ 2) ∧
      (∫⁻ y, δ y) ≤ ENNReal.ofReal (C * logProfile d l a x / (1 + Real.log (1 / a))) ∧
      (∫⁻ y, δ y ^ 2) ≤
        ENNReal.ofReal ((C * logProfile d l a x / (Real.sqrt a * (1 + Real.log (1 / a)))) ^ 2)

end KPZ.SHF
