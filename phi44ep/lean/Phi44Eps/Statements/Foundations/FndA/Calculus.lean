module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Background: facts of calculus and of measure theory (survey rows C6, C8, K4, S6, S8, A1, A6)

Paper `paper/phi44eps.tex`: `LandauInequality` (line 2824), `AlmostAdditive` (line 5285), `SineIntegral` (line 4605), `MidpointRule` (lines 3276, 3652, 4190), `SupByDerivatives` (lines 3064, 4015), `HomogeneousMeasure` (line 3892).
None of them uses another statement of the formalization.
-/

@[expose] public section

open MeasureTheory Set

namespace Phi44Eps

/-- **The inequality `sup|f'|² ≤ 2 sup|f| sup|f''|` on the line** (C6; line 2824). Route: Taylor at `t ± s` gives `2s|f'(t)| ≤ 2M₀ + s²M₂`; take the best `s`. Size 50. -/
def LandauInequality.Stmt : Prop :=
  ∀ (f f' f'' : ℝ → ℝ) (M₀ M₂ : ℝ), (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt f' (f'' t) t) → (∀ t, |f t| ≤ M₀) → (∀ t, |f'' t| ≤ M₂) →
    ∀ t, f' t ^ 2 ≤ 2 * M₀ * M₂

/-- **Almost additive functions** (C8; line 5285). Paper: "A locally bounded function `f` of `s = log ℓ` with this property differs from a linear one by at most `C`, since `2^{-j}f(2^js)` converges to a locally bounded additive function".
The function is considered on `[0,∞)`. Route: as in the paper; an additive function that is bounded on `[0,1]` is linear. Size 90. -/
def AlmostAdditive.Stmt : Prop :=
  ∀ (f : ℝ → ℝ) (C : ℝ), (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |f (s + t) - f s - f t| ≤ C) → (∀ b : ℝ, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) b, |f s| ≤ M) →
    ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → |f s - c * s| ≤ C

/-- **An integral** (A6; line 4605): `∫₀^∞ (t - sin t) t^{-7/2} dt = (8/15)√(π/2)`, an absolutely convergent integral. It gives `ThreeLineIntegral` (Section 12) with polar coordinates.
Route: `t^{-7/2} = Γ(7/2)⁻¹ ∫₀^∞ s^{5/2}e^{-st}ds` and Tonelli (the integrand is nonnegative): `∫₀^∞(t - sin t)e^{-st}dt = s⁻² - (1+s²)⁻¹ = 1/(s²(1+s²))`, so the integral is
`Γ(7/2)⁻¹ ∫₀^∞ s^{1/2}/(1+s²) ds = Γ(7/2)⁻¹ π/√2`. This avoids the improper integrals of the paper. Size 120. -/
def SineIntegral.Stmt : Prop :=
  IntegrableOn (fun t : ℝ => (t - Real.sin t) * t ^ (-(7 / 2 : ℝ))) (Ioi 0) ∧
  ∫ t in Ioi (0 : ℝ), (t - Real.sin t) * t ^ (-(7 / 2 : ℝ)) = 8 / 15 * √(Real.pi / 2)

/-- The closed cube of side `h` with the centre `z` in `ℝ³`. -/
def spaceCube (z : Space) (h : ℝ) : Set Space := {y | ∀ k, |y k - z k| ≤ h / 2}

/-- **The midpoint rule on one cube** (K4, A4; lines 3276 and 3652, for the errors of sums over the lattice `R⁻¹ℤ³`). If the second derivative of `f` is at most `M` on the cube, then `|∫_Q f - h³f(z)| ≤ Mh⁵/8`.
Sums over all cells give the error `O(h²)` with the integral of the maxima of `|D²f|`. Route: Taylor at `z`; the linear part has the integral zero, and `∫_Q |y-z|²dy = h⁵/4`. Size 100. -/
def MidpointRule.Stmt : Prop :=
  ∀ (f : Space → ℝ) (z : Space) (h M : ℝ), 0 ≤ h → ContDiff ℝ 2 f → (∀ y ∈ spaceCube z h, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) →
    |(∫ y in spaceCube z h, f y) - h ^ 3 * f z| ≤ M * h ^ 5 / 8

/-- **The maximum on a unit cube by integrals of derivatives** (S6, S8; line 4015: "By Sobolev's inequality on unit cubes, and a sum over the cubes"). For `f ∈ C³(ℝ³)` the maximum on a unit cube is at most
`3 ∑_{j ≤ 3} ∫_Q ‖D^jf‖`. For random fields take means of powers: `E[sup_Q|f|^b] ≤ C_b ∑_j sup_y E‖D^jf(y)‖^b`.

Form. The paper uses the embedding of `W^{3,b}` in `C²`, `b > 3`; here the derivatives up to order five of a smooth field bound its `C²` norm. In the uses the field is a convolution with a heat kernel, and all derivatives have the
required bounds. Route: on an interval of length one `sup|f| ≤ ∫|f| + ∫|f'|`; in three variables one after the other. The eight mixed derivatives have orders `0,1,1,1,2,2,2,3`. Size 150. -/
def SupByDerivatives.Stmt : Prop :=
  ∀ (f : Space → ℝ) (z : Space), ContDiff ℝ 3 f → ∀ x ∈ spaceCube z 1, |f x| ≤ 3 * ∑ j ∈ Finset.range 4, ∫ y in spaceCube z 1, ‖iteratedFDeriv ℝ j f y‖

/-- **Homogeneous measures that are invariant under rotations** (A1; line 3892). Paper: "the measure `ρ` is invariant under orthogonal transformations, and `ρ(sB) = s^αρ(B)` … it has no atom at the origin. So `ρ` has the density
`𝒜(ε)𝒢`". A measure on `ℝ³`, finite on balls, invariant under linear isometries, and homogeneous of degree `a > 0`, is a multiple of `|x|^{a-3}dx`. That the origin has no mass follows from `a > 0`.

Route: let `σ(B)` be the mass of the cone `{x : 0 < |x| ≤ 1, x/|x| ∈ B}`. It is a finite measure on the sphere, invariant under rotations, hence a multiple of the surface measure; in place of the uniqueness on the sphere: average
`ρ(B)` over `ρ' = |x|^{a-3}dx` and use Fubini for the group `O(3)` with its Haar measure, or compare `∫ f dρ` for `f(x) = e^{-|x-y|²}`, averaged over `|y| = r`. Then `ρ` and the density agree on the sets
`{s < |x| ≤ t, x/|x| ∈ B}`. `HaarToSphere` in Mathlib has the polar coordinates of Lebesgue measure. Size 350. -/
def HomogeneousMeasure.Stmt : Prop :=
  ∀ (ρ : Measure Space) (a : ℝ), 0 < a → (∀ r : ℝ, ρ (Metric.closedBall 0 r) < ⊤) → (∀ U : Space ≃ₗᵢ[ℝ] Space, ρ.map U = ρ) →
    (∀ (s : ℝ) (B : Set Space), 0 < s → MeasurableSet B → ρ ((fun x => s • x) '' B) = ENNReal.ofReal (s ^ a) * ρ B) →
      ∃ c : ℝ, 0 ≤ c ∧ ρ = volume.withDensity fun x => ENNReal.ofReal (c * ‖x‖ ^ (a - 3))

end Phi44Eps
