module

public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Background: integration by parts, the second moment, and the dependence of finite laws on their parameters (survey rows F12, I1, I3)

Facts on `ferroLaw g b J h` on a finite set `X` which `paper/phi44eps.tex` uses without proof: lines 744 and 983 (uniform bounds in the volume), 1041–1043 ("the moments are continuous in the
parameters"; the limit `g → ∞`), 1049 ("the derivative of a moment in an entry of the matrix is a covariance"), 1115–1117 (one spin), 1726, 2414–2447.
That the laws are probability measures with all exponential moments is `FerroLawIsProbability.Stmt` (`FerroLaw.lean`); every statement below uses it.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Integration by parts at one site** (F12; lines 1115, 1902, 2414). For `0 < g < ∞`, a symmetric matrix `J` and a function `F` with the partial derivative `F'` in `φ(x)`,
`E[F'] = E[F (gφ(x)³ - ∑_y J(x,y)φ(y) - h(x))]`. Port: phi44 (Schwinger–Dyson). Route: Fubini, and the integral of a derivative on `ℝ` in the variable `φ(x)`. Size 200. -/
def SiteIntegrationByParts.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g → g < ⊤ → J.IsSymm →
    ∀ (x : X) (F F' : (X → ℝ) → ℝ), Continuous F → Continuous F' → ExpBounded F → ExpBounded F' →
      (∀ φ, HasDerivAt (fun s => F (Function.update φ x s)) (F' φ) (φ x)) →
        Integrable F' (ferroLaw g b J h) ∧ Integrable (fun φ => F φ * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x)) (ferroLaw g b J h) ∧
        ∫ φ, F' φ ∂ferroLaw g b J h = ∫ φ, F φ * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x) ∂ferroLaw g b J h

/-- **A bound of the second moments by the row sums** (F12, I1; line 983: the moments of the free laws in boxes are bounded). It does not depend on the size of `X`, needs no sign of `J`, and
gives the boundedness on which the existence of the free state rests, for `FreeStateExistence` and `FreeStateLimit`. For given `g > 0`, `K`, `H` a number `M` as in the hypothesis exists.
For the Ising model `φ² = b`.

Route: let `m = max_x E[φ(x)²]`, attained at `x`. `SiteIntegrationByParts` with `F = φ(x)` gives `g m² ≤ g E[φ(x)⁴] = 1 + ∑_y J(x,y)E[φ(x)φ(y)] + h(x)E[φ(x)] ≤ 1 + Km + H√m`; the quotient of the
right side by `m²` decreases in `m`. Uses `SiteIntegrationByParts`. Size 120. -/
def SecondMomentByRowSum.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (K H M : ℝ), 0 < g → g < ⊤ → J.IsSymm →
    (∀ x, ∑ y, |J x y| ≤ K) → (∀ x, |h x| ≤ H) → 0 < M → 1 + K * M + H * √M ≤ g.toReal * M ^ 2 →
      ∀ x, Integrable (fun φ => φ x ^ 2) (ferroLaw g b J h) ∧ ∫ φ, φ x ^ 2 ∂ferroLaw g b J h ≤ M

/-- **Finite laws are differentiable in the matrix and the field** (F12; lines 1049, 1726, 929). Along a curve `s ↦ (J_s, h_s)` whose entries have the derivatives `J'`, `h'` at `s₀`, the mean of `F`
has the derivative `cov(F, ½⟨φ,J'φ⟩ + ⟨h',φ⟩)`. It holds for `0 < g ≤ ∞`. Higher derivatives follow by iteration, since `F` times a quadratic function is again of the class.

Route: differentiation under the integral; near `s₀` the exponents are at most `C(1 + ∑φ²)`. Uses `FerroLawIsProbability`.
The curve is differentiable at `s₀` only: use `hasFDerivAt_integral_of_dominated_loc_of_lip'`, or differentiate in the linear variable `(J,h)` and compose. Size 200. -/
def FerroLawDerivative.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : ℝ → Matrix X X ℝ) (h : ℝ → X → ℝ) (J' : Matrix X X ℝ) (h' : X → ℝ) (s₀ : ℝ), IsFerroParam g b →
    (∀ x y, HasDerivAt (fun s => J s x y) (J' x y) s₀) → (∀ x, HasDerivAt (fun s => h s x) (h' x) s₀) →
    ∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F →
      HasDerivAt (fun s => ∫ φ, F φ ∂ferroLaw g b (J s) (h s)) (cov[F, ferroExponent J' h'; ferroLaw g b (J s₀) (h s₀)]) s₀

/-- **Finite laws are continuous in their parameters** (I3; lines 1041–1043), including the limit `g_i → ∞` in which quartic spins become signs. Then only the entries off the diagonal converge, and
`J_i(x,x)/g_i → b`; the weight of one spin is a multiple of `exp(-g_i(φ² - b_i')²/4)` with `b_i' → b`, "so the spins concentrate at `±√b` with equal weights". For the indices with `g_i = ∞` one has
`b_i → b`, and the diagonal is not read. The filter is arbitrary, so the convergence is locally uniform in the parameters. In the paper `J_i(x,x) = -λ_i + O(1)`.

Route: the filter is arbitrary, so prove continuity at the limit point of the space of parameters and compose. For `g < ∞` dominated convergence. For `g = ∞` first one spin without field: `∫ F(s) e^{-g_i(s²-b_i')²/4} ds`, with the variable `s = ±√b + u/√(g_i b)`, normalised by the case `F = 1`; for
`|s| ≥ 2√b + 1` the weight is at most `e^{-cg_i s⁴}`. Then products (`ProductLimitWithGaussianBound`) and the bounded change of density by the other entries. Size 450. -/
def FerroLawContinuous.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ι : Type) (l : Filter ι) (gs : ι → ℝ≥0∞) (bs : ι → ℝ) (Js : ι → Matrix X X ℝ) (hs : ι → X → ℝ)
    (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ),
    (∀ᶠ i in l, IsFerroParam (gs i) (bs i)) → IsFerroParam g b → Tendsto gs l (𝓝 g) →
    (∀ x y, x ≠ y → Tendsto (fun i => Js i x y) l (𝓝 (J x y))) → (∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) →
    (g < ⊤ → ∀ x, Tendsto (fun i => Js i x x) l (𝓝 (J x x))) →
    (g = ⊤ → ∀ x, Tendsto (fun i => if gs i = ⊤ then bs i else Js i x x / (gs i).toReal) l (𝓝 b)) →
    ∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F →
      Integrable F (ferroLaw g b J h) ∧ (∀ᶠ i in l, Integrable F (ferroLaw (gs i) (bs i) (Js i) (hs i))) ∧
        Tendsto (fun i => ∫ φ, F φ ∂ferroLaw (gs i) (bs i) (Js i) (hs i)) l (𝓝 (∫ φ, F φ ∂ferroLaw g b J h))

/-- **Parts without couplings are independent** (lines 758, 983, 1209, 1420, 1459). If no entry of `J` joins the set `{p}` to its complement, then under the law the spins in the two parts are independent, and those in `{p}` have the law
of the ferromagnet on `{p}`. In particular the free law in a smaller set of sites is a marginal of a law on the larger set with fewer couplings, which with `EvenSpinGriffiths` gives the monotonicity in the volume (`FreeLawsIncrease`);
Section 6 uses it for `ferroTwoPointOn` and `cutMatrix`. Route: the density is a product, and the reference measure is a product over the sites. Size 120. -/
def FerroLawDecoupled.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (p : X → Prop) [DecidablePred p] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g →
    (∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) →
      (ferroLaw g b J h).map (fun φ (x : {x // p x}) => φ x) = ferroLaw g b (J.submatrix Subtype.val Subtype.val) (fun x => h x) ∧
      IndepFun (fun φ (x : {x // p x}) => φ x) (fun φ (x : {x // ¬p x}) => φ x) (ferroLaw g b J h)

/-- **The moments in a uniform field on a torus** (line 4637: "On a torus the integration by parts behind (e.ferro.second) gives `λE[φ²(x)] + gE[φ⁴(x)] ≤ 1 + hE[φ(x)]`. Hence the second moments are bounded uniformly in the volume"), for
`h ≥ 0`, with the cutoff `D_R` or without cutoff (`D = 0`).

Route: `SiteIntegrationByParts` with `F = φ(x)`. By translation invariance `E[φ²]` does not depend on the site and `E[φ(x)φ(y)] ≤ E[φ(x)²]`; the rows of `A` have the sum zero and nonpositive entries off the diagonal, so
`∑_y A(x-y)E[φ(x)φ(y)] ≥ 0`; and `D_R ≥ 0`, `E[φ(x)φ(y)] ≥ 0`. Uses `SiteIntegrationByParts`, `EvenSpinGriffiths`, `KernelRowSums` (S5). Size 100. -/
def TorusUniformFieldMoment.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam h : ℝ), 0 < g → g < ⊤ → 0 ≤ h → ∀ (N : ℕ) [NeZero N] (D : TorusSite N → ℝ), (D = 0 ∨ ∃ R : ℝ, 0 < R ∧ D = torusCutKernel N ε R) → ∀ x : TorusSite N,
    let μ : Measure (TorusField N) := torusLaw N ε g lam D fun _ => h
    Integrable (fun φ => φ x ^ 4) μ ∧ lam * ∫ φ, φ x ^ 2 ∂μ + g.toReal * ∫ φ, φ x ^ 4 ∂μ ≤ 1 + h * ∫ φ, φ x ∂μ

/-- **The variance of one spin diverges** (line 1117: "Since `v → ∞` as `λ → -∞`, this shows that `λ_c > -∞`"). For `0 < g < ∞` the second moment of one spin with the weight
`e^{-gs⁴/4 + as²/2}` tends to infinity as `a → ∞`.

Route: for `a > 0` the weight is at least `e^{a²/(8g)}` on an interval of length `c√(a/g)` around `√(a/g)`, and for `s² ≤ K` at most `e^{aK/2}`. So the mass of `{s² ≤ K}` tends to zero. Size 80. -/
def OneSpinVarianceDiverges.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ), 0 < g → g < ⊤ →
    Tendsto (fun a : ℝ => ∫ φ : Unit → ℝ, φ () ^ 2 ∂ferroLaw g b (fun _ _ => a) 0) atTop atTop

end Phi44Eps
