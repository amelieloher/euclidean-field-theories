module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Complex.Exponential

/-!
# Background: Fourier analysis on the torus and on `ℤ³`, and Riemann sums over the momenta (survey rows K6, C4, A7)

Paper `paper/phi44eps.tex`, lines 761, 1083, 1097–1101, 5452–5460. The kernels on the torus of side `N` are defined in the core by sums over the momenta `2πk/N` (`torusLaplaceKernel`). `TorusFourier` gives what the
sections use: convolution of kernels is multiplication of the symbols, and quadratic forms are diagonal. `LatticeFourier` gives the same on `ℤ³` (lines 154, 1101, 2482, 5141, 5237).
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped Topology

namespace Phi44Eps

/-- The Fourier coefficient `f̂(k) = ∑ₓ f(x) e^{-ip·x}` of a function on the torus at the momentum `p = 2πk/N`. -/
noncomputable def torusFourier {N : ℕ} [NeZero N] (f : TorusField N) (k : TorusSite N) : ℂ :=
  ∑ x, (f x : ℂ) * Complex.exp (-(momentumDot (torusMomentum k) (torusRep x) : ℂ) * Complex.I)

/-- **Fourier analysis on the torus** (K6, C4): inversion, Parseval's identity, kernels as convolution operators, their quadratic forms, and the convolution of two kernels, for arbitrary functions `F`, `G` of the Laplacian.

Used for the pseudo-inverse in Lemma 5.9(i) (line 1083: `A⁻¹` on functions of mean zero), for the semigroup and the kernels of Sections 9 and 15 on tori, and for the row sums `∑ₓ F(-Δ)(0,x) = F(0)`.
Route: `ZMod.dft` in each coordinate, or directly the orthogonality of the characters; `torusRep` may be replaced by any representative. Size 300. -/
def TorusFourier.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N],
    (∀ (f : TorusField N) (x : TorusSite N),
      ((f x : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 3 * ∑ k, torusFourier f k * Complex.exp ((momentumDot (torusMomentum k) (torusRep x) : ℂ) * Complex.I)) ∧
    (∀ f : TorusField N, ∑ x, f x ^ 2 = (N : ℝ)⁻¹ ^ 3 * ∑ k, ‖torusFourier f k‖ ^ 2) ∧
    (∀ (F : ℝ → ℝ) (f : TorusField N) (k : TorusSite N),
      torusFourier (fun x => ∑ y, torusLaplaceKernel N F (x - y) * f y) k = (F (lapSymbol (torusMomentum k)) : ℂ) * torusFourier f k) ∧
    (∀ (F : ℝ → ℝ) (f : TorusField N),
      ∑ x, ∑ y, f x * torusLaplaceKernel N F (x - y) * f y = (N : ℝ)⁻¹ ^ 3 * ∑ k, F (lapSymbol (torusMomentum k)) * ‖torusFourier f k‖ ^ 2) ∧
    (∀ (F G : ℝ → ℝ) (x : TorusSite N), ∑ y, torusLaplaceKernel N F (x - y) * torusLaplaceKernel N G y = torusLaplaceKernel N (fun u => F u * G u) x) ∧
    (∀ (F : ℝ → ℝ) (x : TorusSite N), torusLaplaceKernel N F (-x) = torusLaplaceKernel N F x) ∧
    (∀ F : ℝ → ℝ, ∑ x, torusLaplaceKernel N F x = F 0) ∧
    (∀ k : TorusSite N, lapSymbol (torusMomentum k) = 0 ↔ k = 0)

/-- The Fourier transform `â(p) = ∑ₓ a(x) e^{-ip·x}` of a summable function on `ℤ³`. -/
noncomputable def latticeFourier (a : Site → ℝ) (p : Space) : ℂ := ∑' x, (a x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)

/-- The Fourier coefficient `(2π)⁻³ ∫_{[-π,π]³} f(p) e^{ip·x} dp`. -/
noncomputable def zoneCoefficient (f : Space → ℂ) (x : Site) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) ^ 3 * ∫ p in brillouinZone, f p * Complex.exp ((momentumDot p x : ℂ) * Complex.I)

/-- **Fourier analysis on `ℤ³`** (A7, K1): for `a, b ∈ ℓ¹(ℤ³)` inversion and Plancherel's formula; the convolution of `a ∈ ℓ¹` with the Fourier coefficients of an integrable function `f` has the symbol `âf`; a kernel `F(-Δ) ∈ ℓ¹` with a continuous function `F` has the symbol `F(ω₀(p))` (its Fourier series converges to the symbol; Mathlib: `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`); and the quadratic form of a
kernel `F(-Δ)` with an integrable symbol on functions of finite support.

Used for the semigroup of heat kernels (`HeatKernelBasic`), for `A A⁻¹ = 1` where `1/ω` is integrable but `A⁻¹ ∉ ℓ¹` (`GreenKernelInverse`), for `⟨f,A⁻¹f⟩` in Lemma 5.9(ii) (line 1101), for `G_R⁰ = (A+D_R)⁻¹` (line 2482), and at lines 5141 and 5237.
Route: orthogonality of the characters on `[-π,π]³` (Fubini and one variable), and Fubini for the sum over `y` with `∑|a(y)| ∫|f| < ∞`. Size 250. -/
def LatticeFourier.Stmt : Prop :=
  (∀ a : Site → ℝ, Summable a → Continuous (latticeFourier a) ∧ ∀ x, zoneCoefficient (latticeFourier a) x = (a x : ℂ)) ∧
  (∀ a b : Site → ℝ, Summable a → Summable b →
    Summable (fun x => a x * b x) ∧ ((∑' x, a x * b x : ℝ) : ℂ) = ((2 * Real.pi : ℂ)⁻¹) ^ 3 * ∫ p in brillouinZone, latticeFourier a p * starRingEnd ℂ (latticeFourier b p)) ∧
  (∀ (a : Site → ℝ) (f : Space → ℂ), Summable a → IntegrableOn f brillouinZone → ∀ x,
    HasSum (fun y => (a (x - y) : ℂ) * zoneCoefficient f y) (zoneCoefficient (fun p => latticeFourier a p * f p) x)) ∧
  (∀ F : ℝ → ℝ, ContinuousOn F (Set.Ici 0) → Summable (laplaceKernel F) → ∀ p : Space, latticeFourier (laplaceKernel F) p = (F (lapSymbol p) : ℂ)) ∧
  ∀ (F : ℝ → ℝ) (s : Finset Site) (f : Site → ℝ), IntegrableOn (fun p => F (lapSymbol p)) brillouinZone →
    (∀ x, (laplaceKernel F x : ℂ) = zoneCoefficient (fun p => (F (lapSymbol p) : ℂ)) x) ∧
    ∑ x ∈ s, ∑ y ∈ s, f x * laplaceKernel F (x - y) * f y =
      (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, F (lapSymbol p) * ‖∑ x ∈ s, (f x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)‖ ^ 2

/-- **Riemann sums with the singularity of the infrared bound** (K6; line 1097: "a sum over the momenta `p ≠ 0`, which converges to `⟨f,A⁻¹f⟩` since `1/ω` is integrable"). For a continuous function `f` that is periodic with the period `2π`
in every coordinate, `N⁻³ ∑_k f(2πk/N)/ω(2πk/N) → (2π)⁻³ ∫_{[-π,π]³} f/ω`. The term `k = 0` is zero in Lean (`0⁻¹ = 0`), so the sum is that over `p ≠ 0`. In the use `f(p) = |f̂(p)|²` is a trigonometric polynomial.

Route: `ω(p) ≥ c|p|^α` for the representative in `[-π,π]³`, `α < 3`. On `|p| ≥ δ` the function is Riemann integrable; the sum over `0 < |p| < δ` is at most `C ∑ N⁻³|p|^{-α} ≤ Cδ^{3-α}` uniformly in `N`, by comparison with the
integral over cells. Size 300. -/
def SingularRiemannSum.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ f : Space → ℝ, Continuous f → (∀ (p : Space) (z : Site), f (p + (2 * Real.pi) • siteToSpace z) = f p) →
    ∀ (Ns : ℕ → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns atTop atTop →
      Tendsto (fun i => ((Ns i : ℕ) : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite (Ns i), f (torusMomentum k) * (latticeSymbol ε (torusMomentum k))⁻¹) atTop
        (𝓝 ((2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, f p * (latticeSymbol ε p)⁻¹))

/-- **Riemann sums over pairs of momenta** (background; line 8491: "for large `n` the sum is close to an integral"). For a continuous function that is periodic with the period `2π` in every coordinate. -/
def PairRiemannSum.Stmt : Prop :=
  ∀ F : Space × Space → ℝ, Continuous F → (∀ (p : Space × Space) (z z' : Site), F (p.1 + (2 * Real.pi) • siteToSpace z, p.2 + (2 * Real.pi) • siteToSpace z') = F p) →
    ∀ (Ns : ℕ → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns atTop atTop →
      Tendsto (fun i => ((Ns i : ℕ) : ℝ)⁻¹ ^ 6 * ∑ k : TorusSite (Ns i), ∑ k' : TorusSite (Ns i), F (torusMomentum k, torusMomentum k')) atTop
        (𝓝 ((2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, F p))

/-- **Sums over two momenta converge to integrals, uniformly in a compact family** (background; line 9148: "Since the side of the torus is large, sums over momenta may be replaced by integrals"). `S₁, S₂, S₃` are symbols that depend continuously on
a parameter `τ` in a compact space and on `X ≥ 0`. In Lemma 20.12 `ε`, `g`, `R` are fixed, `τ = (r₀,t)` or `(r₀,t,t')` lies in a compact set, and the symbols vanish near `X = 0`, so no singular integrand occurs. -/
def TripleRiemannSum.Stmt : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (S : Fin 3 → T → ℝ → ℝ), (∀ i, ContinuousOn (fun p : T × ℝ => S i p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) →
    ∀ η > (0 : ℝ), ∃ n₀ : ℕ, ∀ (N : ℕ) [NeZero N], n₀ ≤ N → ∀ τ : T,
      |(∑ x, torusLaplaceKernel N (S 0 τ) x * torusLaplaceKernel N (S 1 τ) x * torusLaplaceKernel N (S 2 τ) x) -
        (2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, S 0 τ (lapSymbol p.1) * S 1 τ (lapSymbol p.2) * S 2 τ (lapSymbol (p.1 + p.2))| ≤ η

end Phi44Eps
