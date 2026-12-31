module

public import Phi44Eps.Defs.Core.Running
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Gaussian field with the cutoff `R`

Paper `paper/phi44eps.tex`, lines 2479–2489, 2522, 2592–2598.

* `cutMultiplier ε R s = c_α ∫_{R²}^∞ e^{-ts} t^{-1-α/2} dt`: `D_R` is this function of `-Δ` (e.DR). So `D̂_R(p) = cutMultiplier ε R (ω₂(p))`, with `ω₂ = lapSymbol`.
* `gaussianCutKernel ε R x = G_R⁰(x)`, the kernel of `(A + D_R)⁻¹` (line 2482): the function `1/(s^{α/2} + D̂_R(s))` of `-Δ`.
* `cutoffProfile ε = F` (e.crit.F, line 2484), a function on `ℝ`.
* `gaussianProfile ε R = P_R⁰` (line 2487).

Statements (facts of the paper without a number, each cited by its display):
* `CutoffSymbol.Stmt`: (e.crit.F).
* `CutoffProfileEquation.Stmt`: (e.crit.Fode), with the elementary properties of `F` that the paper uses.
* `GaussianCutoffKernel.Stmt`: `G_R⁰` is the inverse of `A + D_R`, it is nonnegative with the sum `1/d_R`, its equation in `R`, and its limit `A⁻¹(x)`.
* `GaussianProfileMoments.Stmt`: the moments of `P_R⁰` are bounded uniformly in `R ≥ 1` (line 2489).

They hold for `0 ≤ ε ≤ 1/5`, the range of Section 5, which contains `[0, ε_*)`. No `g` and no mass occur.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Phi44Eps

/-- For `R > 0` and `s ≥ 0`, the multiplier `c_α ∫_{R²}^∞ e^{-ts} t^{-1-α/2} dt` of `D_R` as a function of `-Δ` (e.DR, line 179; `D̂_R` in e.crit.F, line 2484). -/
def cutMultiplier (ε R s : ℝ) : ℝ := subordConst ε * ∫ t in Set.Ioi (R ^ 2), Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)

/-- For `R > 0`, the kernel `G_R⁰(x)` of `(A + D_R)⁻¹` (line 2482). The denominator is at least a positive number on the Brillouin zone, so the integrand is bounded. -/
def gaussianCutKernel (ε R : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => (s ^ (alphaExp ε / 2) + cutMultiplier ε R s)⁻¹) x

/-- The function `F(s) = 1/Γ(1-α/2) + c_α ∫_0^1 (1 - e^{-ts}) t^{-1-α/2} dt` (e.crit.F, line 2484). The integral converges absolutely for every real `s`, since `α < 2`. -/
def cutoffProfile (ε s : ℝ) : ℝ :=
  (Real.Gamma (1 - alphaExp ε / 2))⁻¹ + subordConst ε * ∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2)

/-- The probability measure `P_R⁰` on `ℝ³` that gives the point `x/R` the weight `d_R G_R⁰(x)` (line 2487). -/
def gaussianProfile (ε R : ℝ) : Measure Space :=
  Measure.sum fun x : Site => ENNReal.ofReal (cutMass ε R * gaussianCutKernel ε R x) • Measure.dirac (scaledSite R x)

/-- **The symbol of `A + D_R`** (e.crit.F, line 2484; a display without a number). Paper: "By (e.subordination) and (e.DR) the symbol of `A + D_R` is
`ω(p) + D̂_R(p) = R^{-α} F(R² ω₂(p))`."

Form. The first clause identifies the multiplier: `D̂_R(p) = ∑ₓ D_R(x) cos(p·x)`, an absolutely convergent series (`D_R` is even, so the sine part vanishes), is
`cutMultiplier ε R (ω₂(p))`, and `D_R` is the kernel of this function of `-Δ`. The second clause is the display, for every `s ≥ 0` in place of `ω₂(p)`. -/
def CutoffSymbol.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ R : ℝ, 0 < R →
    Summable (cutKernel ε R) ∧
    (∀ x : Site, cutKernel ε R x = laplaceKernel (cutMultiplier ε R) x) ∧
    (∀ p : Space, ∑' x : Site, cutKernel ε R x * Real.cos (momentumDot p x) = cutMultiplier ε R (lapSymbol p)) ∧
    ∀ s : ℝ, 0 ≤ s → s ^ (alphaExp ε / 2) + cutMultiplier ε R s = R ^ (-alphaExp ε) * cutoffProfile ε (R ^ 2 * s)

/-- **The equation of `F`** (e.crit.Fode, line 2595; a display without a number). Paper: "`2s F'(s) = αF(s) - αF(0) e^{-s}`,
`F(s) = s^{α/2} + c_α ∫_1^∞ e^{-ts} t^{-1-α/2} dt`."

Form. The first formula holds for every real `s`, the second one for `s ≥ 0`. The statement also contains what the paper says about `F` at lines 2489 and 2587 and uses at line
8842: `F` is smooth (the paper: entire), `F(0) = 1/Γ(1-α/2) > 0`, `F` increases on `[0,∞)`, so `F ≥ F(0)`, and `F'` is bounded there by an absolute constant. The bound
`F(s) ≥ s^{α/2}` (line 8842) follows from the second formula. -/
def CutoffProfileEquation.Stmt : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 →
    ContDiff ℝ ∞ (cutoffProfile ε) ∧
    cutoffProfile ε 0 = (Real.Gamma (1 - alphaExp ε / 2))⁻¹ ∧ 0 < cutoffProfile ε 0 ∧
    MonotoneOn (cutoffProfile ε) (Set.Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → |deriv (cutoffProfile ε) s| ≤ C) ∧
    (∀ s : ℝ, 2 * s * deriv (cutoffProfile ε) s = alphaExp ε * cutoffProfile ε s - alphaExp ε * cutoffProfile ε 0 * Real.exp (-s)) ∧
    ∀ s : ℝ, 0 ≤ s → cutoffProfile ε s = s ^ (alphaExp ε / 2) + subordConst ε * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)

/-- **The covariance `G_R⁰`** (facts without a number, lines 2482, 2487, 2522, 2636). Paper: "With the cutoff `R` the latter has the covariance `G_R⁰ := (A + D_R)⁻¹`"; "So
`∑ₓ G_R⁰(x) = 1/d_R`"; "For the Gaussian field `y_R = 1` and `V₂ = 0`, so `R ∂_R u_R⁰ = α(u_R⁰ K_R u_R⁰ - u_R⁰)`" for `u_R⁰ = d_R G_R⁰`; "`G_R⁰(x) → A⁻¹(x)` since the symbols
decrease to `ω`".

Form. The products are convolutions, written as absolutely convergent series. The equation is stated for `G_R⁰` itself, `R ∂_R G_R⁰ = α d_R G_R⁰ K_R G_R⁰`, as (e.flow.G) with
`V₂ = 0`; it is equivalent to the one for `u_R⁰`, since `R ∂_R d_R = -α d_R`. Every product with nonnegative kernels that the paper forms is summable because the three
kernels are. That `G_R⁰` is nonnegative is used where `P_R⁰` is called a probability measure. The third clause gives the characteristic function of `P_R⁰`,
`F(0)/F(R² ω₂(q/R))` (line 2489), with (e.crit.F) and `p = q/R`; line 4240 uses it. -/
def GaussianCutoffKernel.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 →
    (∀ R : ℝ, 0 < R →
      (∀ x : Site, 0 ≤ gaussianCutKernel ε R x) ∧
      HasSum (gaussianCutKernel ε R) (cutMass ε R)⁻¹ ∧
      (∀ p : Space, ∑' x : Site, gaussianCutKernel ε R x * Real.cos (momentumDot p x) =
        (lapSymbol p ^ (alphaExp ε / 2) + cutMultiplier ε R (lapSymbol p))⁻¹) ∧
      Summable (kineticKernel ε) ∧
      (∀ x : Site, ∑' y : Site, (kineticKernel ε (x - y) + cutKernel ε R (x - y)) * gaussianCutKernel ε R y = if x = 0 then 1 else 0) ∧
      ∀ x : Site,
        Summable (fun y : Site × Site => gaussianCutKernel ε R y.1 * smoothingKernel R y.2 * gaussianCutKernel ε R (x - y.1 - y.2)) ∧
        HasDerivAt (fun r => gaussianCutKernel ε r x)
          (R⁻¹ * (alphaExp ε * cutMass ε R *
            ∑' y : Site × Site, gaussianCutKernel ε R y.1 * smoothingKernel R y.2 * gaussianCutKernel ε R (x - y.1 - y.2))) R) ∧
    ∀ x : Site, Tendsto (fun R : ℝ => gaussianCutKernel ε R x) atTop (𝓝 (greenKernel ε x))

/-- **The moments of `P_R⁰`** (line 2489, a fact without a number). Paper: "The moments of `P_R⁰` of every order are bounded uniformly in `R ≥ 1`."

Form. The bound of the `k`-th moment is chosen before `ε` and `R`. The probability measure is asserted; it is `∑ₓ G_R⁰(x) = 1/d_R` with `G_R⁰ ≥ 0`. -/
def GaussianProfileMoments.Stmt : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ R : ℝ, 1 ≤ R →
    IsProbabilityMeasure (gaussianProfile ε R) ∧
    Integrable (fun z : Space => ‖z‖ ^ k) (gaussianProfile ε R) ∧
    ∫ z, ‖z‖ ^ k ∂gaussianProfile ε R ≤ C

/-! ### Checks -/

/-- `F(0) = 1/Γ(1 - α/2)`, by the formula. -/
theorem cutoffProfile_zero (ε : ℝ) : cutoffProfile ε 0 = (Real.Gamma (1 - alphaExp ε / 2))⁻¹ := by
  simp [cutoffProfile]

/-- `d_R = R^{-α} F(0)`: the display (e.crit.F) at `p = 0` (line 2484). -/
theorem cutMass_eq_mul_cutoffProfile (ε R : ℝ) : cutMass ε R = R ^ (-alphaExp ε) * cutoffProfile ε 0 := by
  rw [cutoffProfile_zero, cutMass, div_eq_mul_inv]

/-- `D̂_R(0) = d_R`: the multiplier of `D_R` at zero is the sum of its kernel (e.DR). -/
theorem cutMultiplier_zero {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 < R) :
    cutMultiplier ε R 0 = cutMass ε R := by
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  have h2 : (R ^ 2) ^ (-1 - alphaExp ε / 2 + 1) = R ^ (-alphaExp ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  have h1 : ∫ t in Set.Ioi (R ^ 2), t ^ (-1 - alphaExp ε / 2) = -(R ^ 2) ^ (-1 - alphaExp ε / 2 + 1) / (-1 - alphaExp ε / 2 + 1) :=
    integral_Ioi_rpow_of_lt (by linarith) (by positivity)
  simp only [cutMultiplier, mul_zero, Real.exp_zero, one_mul]
  rw [h1, h2, subordConst, cutMass]
  field_simp
  ring_nf
  field_simp

end Phi44Eps
