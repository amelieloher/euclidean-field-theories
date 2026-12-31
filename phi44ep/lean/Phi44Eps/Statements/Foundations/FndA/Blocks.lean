module

public import Phi44Eps.Statements.S5.FiniteStatements

/-!
# Background: quartic spins as limits of blocks of signs (survey row F2)

Paper `paper/phi44eps.tex`, lines 760–766 (Griffiths and Simon). `SignApproximation.Stmt` of Section 5 is the statement for a finite ferromagnet; here it is split into one site and the
passage to finitely many sites:

* `BlockSpinOneSite`: one block with the couplings `1/N` only;
* `ProductLimitWithGaussianBound`: convergence of a product of laws from that of the factors, for functions with a Gaussian bound.

Then `SignApproximation` is a change of density: the couplings `η_N² J(x,y)` and the field give the factor `exp (½⟨φ_N, Jφ_N⟩ + ⟨h, φ_N⟩)`, a continuous function of the block spins that is at
most `C e^{C∑φ²}`. Numerator and denominator converge, and the limit of the denominator is positive. Remaining size of `SignApproximation`: 350.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **One block of signs** (F2, line 763). For `N` signs with the couplings `1/N` and `φ_N = η_N ∑_a σ(a)`, the means of `F(φ_N)` converge to those of the law with the density proportional to
`e^{-gs⁴/4}`, for every continuous `F` with a Gaussian bound.

Route: by Hubbard–Stratonovich `e^{S²/(2N)} = ∫ e^{Su} e^{-Nu²/2} du · (N/2π)^{1/2}`, so the weight of the signs is an average of independent signs in the field `u`, whose sum has the Laplace
transform `(cosh u)^N`. After the change of variable `u = v/(Nη_N)` the density in `v` is `exp(-N(u²/2 - log cosh u))`, and `N(u²/2 - log cosh u) → N u⁴/12 = g v⁴/4`, since
`N³η_N⁴ = 1/(3g)`. The law of `φ_N` differs from that of `v` by the convolution with a Gaussian law of variance `Nη_N² → 0`: first the exponential functions `F`, which
determine the limit. The Gaussian bound is uniform: for every `C` the means of `e^{Cφ_N²}` are bounded in `N`, by the same formula with `1/N + 2Cη_N²` in place of `1/N`. No Stirling formula.
Alternative: port the direct proof (local limit theorem for the binomial law), about 2,360 lines. Size 600. -/
def BlockSpinOneSite.Stmt : Prop :=
  ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ F : ℝ → ℝ, Continuous F → (∃ C : ℝ, ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) →
    let μ : (N : ℕ) → Measure (Fin N → ℝ) := fun N => ferroLaw ⊤ 1 (fun _ _ => (N : ℝ)⁻¹) 0
    let w : ℝ → ℝ := fun s => Real.exp (-(g.toReal / 4 * s ^ 4))
    Integrable w ∧ 0 < ∫ s, w s ∧ Integrable (fun s => F s * w s) ∧
    (∀ N : ℕ, Integrable (fun σ => F (blockScale g N * ∑ a, σ a)) (μ N)) ∧
    Tendsto (fun N : ℕ => ∫ σ, F (blockScale g N * ∑ a, σ a) ∂μ N) atTop (𝓝 ((∫ s, F s * w s) / ∫ s, w s))

/-- **Products of convergent laws** (F2). If at every site the laws `μ i x` on `ℝ` converge to `ν x` against all continuous functions with a Gaussian bound, then so do the
products on `ℝ^X`. The filter is arbitrary.

Route: weak convergence of the product (`ProbabilityMeasure.pi` is continuous in Mathlib); the means of `e^{C'∑φ²}`, `C' > C`, are products of convergent factors, hence bounded, which gives the
uniform integrability: cut `F` off by a function of `∑φ²`. Size 200. -/
def ProductLimitWithGaussianBound.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ι : Type) (l : Filter ι) (μ : ι → X → Measure ℝ) (ν : X → Measure ℝ),
    (∀ i x, IsProbabilityMeasure (μ i x)) → (∀ x, IsProbabilityMeasure (ν x)) →
    (∀ (x : X) (F : ℝ → ℝ), Continuous F → (∃ C : ℝ, ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) →
      Integrable F (ν x) ∧ (∀ᶠ i in l, Integrable F (μ i x)) ∧ Tendsto (fun i => ∫ s, F s ∂μ i x) l (𝓝 (∫ s, F s ∂ν x))) →
    ∀ F : (X → ℝ) → ℝ, Continuous F → (∃ C : ℝ, ∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x, φ x ^ 2)) →
      Integrable F (Measure.pi ν) ∧ (∀ᶠ i in l, Integrable F (Measure.pi (μ i))) ∧
        Tendsto (fun i => ∫ φ, F φ ∂Measure.pi (μ i)) l (𝓝 (∫ φ, F φ ∂Measure.pi ν))

end Phi44Eps
