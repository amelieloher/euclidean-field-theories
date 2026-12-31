module

public import Phi44Eps.Statements.S5.FiniteStatements
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Background: the theorem of Lee and Yang in the form of Newman (survey row F7)

Paper `paper/phi44eps.tex`, line 831: "We use the theorem of Lee and Yang in the form of Newman." The conclusion is `LeeYang.Stmt` of Section 5 (Lemma 5.3); it is cut here into

* `LeeYangZeros`: the zeros of the Laplace transform, for signs;
* `NewmanProductSigns`: the product formula for signs;
* `NewmanProductLimit`: the class of laws with a product formula is closed under limits in law with bounded variances;
* `NewmanProductCumulants`: the cumulants of a law in the class.

`LeeYang.Stmt` follows: an `IsFerromagneticSum` with `g = ∞` is a sum of signs, one with `g < ∞` is a limit of sums of signs (`SignApproximation`), and an `IsLeeYangLaw` is a limit of these. Remaining size 120.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps

/-- `E[e^{zX}] = e^{vz²/2} ∏_j (1 + u_j z²)` for all `z ∈ ℂ`, with `v ≥ 0` and a summable sequence `u_j ≥ 0` (e.ferro.LY, line 837). A finite family is completed by zeros. -/
structure IsNewmanProduct (ν : Measure ℝ) (v : ℝ) (u : ℕ → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  expMoments : ∀ C : ℝ, Integrable (fun s => Real.exp (C * |s|)) ν
  nonneg : 0 ≤ v
  nonneg_seq : ∀ j, 0 ≤ u j
  summable : Summable u
  transform : ∀ z : ℂ, Multipliable (fun j => 1 + (u j : ℂ) * z ^ 2) ∧
    ∫ s, Complex.exp (z * s) ∂ν = Complex.exp (v * z ^ 2 / 2) * ∏' j, (1 + (u j : ℂ) * z ^ 2)

/-- **The theorem of Lee and Yang** (F7): for signs with ferromagnetic couplings and `f ≥ 0`, `E[e^{z⟨f,σ⟩}] ≠ 0` for `Re z ≠ 0`. Some or all `f(x)` may be zero.

Route: the polynomial `∑_S ∏_{x∈S} w_x ∏_{x∈S,y∉S} e^{-2J(x,y)}` has no zeros with `|w_x| < 1` for all `x` (Asano's contraction, or the induction of Lee and Yang); `w_x = e^{-2zf(x)}`. If some `f(x) = 0`, take
the limit `f(x) ↓ 0` with Hurwitz's theorem on `{Re z > 0}`; the limit is positive at real `z`. Port: V1 `LeeYang/Ising.lean`, 405 lines. Size 150. -/
def LeeYangZeros.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (J : Matrix X X ℝ) (f : X → ℝ), IsFerromagnetic J → (∀ x, 0 ≤ f x) →
    ∀ z : ℂ, z.re ≠ 0 → ∫ φ, Complex.exp (z * ((∑ x, f x * φ x : ℝ) : ℂ)) ∂ferroLaw ⊤ 1 J 0 ≠ 0

/-- **The product formula for signs** (F7), without Hadamard's factorisation theorem.

Route: let first `f(x) ∈ δℕ`. Then `E[e^{z⟨f,σ⟩}] = E[cosh(z⟨f,σ⟩)]` is a polynomial in `cosh(δz)`, and by `LeeYangZeros` its zeros are of the form `cos θ_j`, `θ_j ∈ (0,π]`. So it is the finite product of
`(cosh(δz) - cos θ_j)/(1 - cos θ_j)`, and by Euler's product for the sine (in Mathlib) each factor is `∏_{k ∈ ℤ}(1 + δ²z²/(θ_j + 2πk)²)`. For real `f` approximate, with `NewmanProductLimit`.
Uses `LeeYangZeros`, `NewmanProductLimit`. Size 400. -/
def NewmanProductSigns.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (J : Matrix X X ℝ) (f : X → ℝ), IsFerromagnetic J → (∀ x, 0 ≤ f x) →
    ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((ferroLaw ⊤ 1 J 0).map fun φ => ∑ x, f x * φ x) v u

/-- **Limits of laws with a product formula** (F7; line 835: "a limit in law of such variables with bounded variances").

Route: `v_k + 2∑_j u_{k,j} = E[X_k²] ≤ C`, so `|E[e^{zX_k}]| ≤ e^{C|z|²/2}`, which gives uniform exponential moments. Order `u_{k,·}` decreasingly, so that `u_{k,j} ≤ C/(2(j+1))`, and take a subsequence with
`u_{k,j} → u_j` for every `j` and `v_k + 2∑_j u_{k,j} → s`; put `v = s - 2∑_j u_j ≥ 0` (Fatou). For small `|z|` the logarithm `v_kz²/2 + ∑_j log(1+u_{k,j}z²)` converges to the required one, since
`∑_j u_{k,j}² ` and the higher sums converge; then for all `z` by locally uniform convergence of the products. Size 400. -/
def NewmanProductLimit.Stmt : Prop :=
  ∀ (ν' : ℕ → Measure ℝ) (vs : ℕ → ℝ) (us : ℕ → ℕ → ℝ) (ν : Measure ℝ) (C : ℝ), (∀ k, IsNewmanProduct (ν' k) (vs k) (us k)) → (∀ k, ∫ s, s ^ 2 ∂ν' k ≤ C) →
    IsProbabilityMeasure ν → (∀ F : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ s, F s ∂ν' k) atTop (𝓝 (∫ s, F s ∂ν))) →
      ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ν v u

/-- **The cumulants of a law with a product formula** (F7; e.ferro.LYcum, line 839): `v + 2∑_j u_j = E[X²]`, and for `n ≥ 2`
`(-1)^{n-1} cum_{2n}(X)/(2n)! = (1/n) ∑_j u_j^n ≤ (1/n)(-cum₄(X)/12)^{n/2}`. The cumulants of odd order vanish.

Route: compare the power series at zero of `log E[e^{tX}]`, whose coefficients are the cumulants (`JointCumulantDerivative`, P1a, with one variable), and of `vt²/2 + ∑_j log(1+u_jt²)`; the bound is `∑ u_j^n ≤ (∑ u_j²)^{n/2}`. Size 250. -/
def NewmanProductCumulants.Stmt : Prop :=
  ∀ (ν : Measure ℝ) (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ν v u →
    v + 2 * ∑' j, u j = ∫ s, s ^ 2 ∂ν ∧
    (∀ n : ℕ, jointCumulant ν (fun (_ : Fin (2 * n + 1)) s => s) = 0) ∧
    ∀ n : ℕ, 2 ≤ n →
      Summable (fun j => u j ^ n) ∧
      (-1) ^ (n - 1) * jointCumulant ν (fun (_ : Fin (2 * n)) s => s) / (2 * n).factorial = (∑' j, u j ^ n) / n ∧
      (∑' j, u j ^ n) / n ≤ (-jointCumulant ν (fun (_ : Fin 4) s => s) / 12) ^ ((n : ℝ) / 2) / n

end Phi44Eps
