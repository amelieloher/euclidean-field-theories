module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The number `γ₂`

Background for Lemma 19.1 and Theorem 1.4 (paper `paper/phi44eps.tex`, lines 398–410, 8031–8081; survey row B21): `γ₂` is finite, it is an integral over a part of the unit square, and `0.0463 ≤ γ₂ < 0.0464`.

The paper has "Numerical integration gives `γ₂ = 0.04630…`". Here the last integral `(4/9) ∬ ds du/(1+s³+u³)` over `{0 ≤ s,u ≤ 1, s²+u² ≥ 1}` has a smooth and bounded integrand, and a polynomial bound of degree six in
`r = (5/4 - s³ - u³)/(9/4)` gives the digits: `1/(1+x) = (4/9) ∑ r^k`. The integrals of the monomials over the region are of the form `a + bπ` with rational `a, b`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps

/-- **Integrals of homogeneous functions** (e.upper.polar, line 8058). Paper: "Let `Q ≥ 0` be a function on `ℝ³ × ℝ³` that is homogeneous of degree `-6` […]. For every function `f` that is homogeneous of degree one and positive almost
everywhere, […] `∬_{a≤f≤b} Q = ⟨Q⟩ log(b/a)`. The right side does not depend on `f`."

Form. For every function `G` of `f` in place of the indicator function of `[a,b]`: `∬ Q G(f) = ⟨Q⟩ ∫₀^∞ G(t) dt/t`, with one number `⟨Q⟩ ∈ [0,∞]` for all `f` and `G`. No integral over a sphere is needed: by Tonelli's theorem and the
scaling, `⟨Q⟩ = ∬ Q 1_{1 ≤ f' ≤ e}` for any other `f'`. -/
def HomogeneousIntegral.Stmt : Prop :=
  ∀ Q : Space × Space → ℝ≥0∞, Measurable Q → (∀ (c : ℝ) (q : Space × Space), 0 < c → Q (c • q) = .ofReal (c ^ (-6 : ℝ)) * Q q) →
    ∃ I : ℝ≥0∞, ∀ f : Space × Space → ℝ, Measurable f → (∀ (c : ℝ) (q : Space × Space), 0 < c → f (c • q) = c * f q) → (∀ᵐ q, 0 < f q) →
      ∀ G : ℝ → ℝ≥0∞, Measurable G → ∫⁻ q, Q q * G (f q) = I * ∫⁻ t in Ioi (0 : ℝ), G t * .ofReal t⁻¹

/-- **Bipolar coordinates** (line 8080). Paper: "In the coordinates `t₁ = |q|` and `t₂ = |ê + q|` Lebesgue measure becomes `2π t₁ t₂ dt₁ dt₂` on the set `|t₁-1| ≤ t₂ ≤ t₁+1`", for a unit vector `ê`. -/
def BipolarCoordinates.Stmt : Prop :=
  ∀ e : Space, ‖e‖ = 1 → ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
    ∫⁻ q : Space, G (‖q‖, ‖e + q‖) = ∫⁻ t in {t : ℝ × ℝ | 0 < t.1 ∧ |t.1 - 1| ≤ t.2 ∧ t.2 ≤ t.1 + 1}, .ofReal (2 * Real.pi * t.1 * t.2) * G t

/-- **`γ₂` is finite and is a double integral** (the first equality in e.upper.double, line 8045). -/
def GammaTwoDouble.Stmt : Prop :=
  let S : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ |t.1 - 1| ≤ t.2 ∧ t.2 ≤ t.1 + 1}
  let G : ℝ × ℝ → ℝ := fun t => t.2 / (√t.1 * (1 + t.1 ^ (3 / 2 : ℝ) + t.2 ^ (3 / 2 : ℝ)) ^ 2)
  Integrable gammaTwoIntegrand ∧ IntegrableOn G S ∧ gammaTwo = 1 / 9 * ∫ t in S, G t

/-- **`γ₂` is an integral over the unit square outside the unit disc** (background; not in the paper): `γ₂ = (4/9) ∬_{0≤s,u≤1, s²+u²≥1} ds du/(1+s³+u³)`. -/
def GammaTwoSquare.Stmt : Prop :=
  gammaTwo = 4 / 9 * ∫ p in {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}, 1 / (1 + p.1 ^ 3 + p.2 ^ 3)

/-- **The digits of `γ₂`** (lines 409 and 8080). -/
def GammaTwoDigits.Stmt : Prop := 0.0463 ≤ gammaTwo ∧ gammaTwo < 0.0464

end Phi44Eps
