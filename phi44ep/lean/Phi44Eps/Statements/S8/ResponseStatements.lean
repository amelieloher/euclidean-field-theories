module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Statements.S8.Insertion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Slow variation, the growth of an insertion, insertion and bare mass

Paper `paper/phi44eps.tex`, lines 2290–2436: (e.crit.slow), Lemma 8.1 (`l.crit.response`), line 2322, Lemma 8.2 (`l.crit.mass`).

**Constants.** `C`, `c` before `ForStaticConstants` do not depend on `δ, g_w, R_*`. In Lemma 8.2 they stand after `fun K`: its proof compares kernels at the length `R_*`, "with constants that depend on `R_*`" (line 2378). A constant
never depends on `ε`, `g`, the mass, `r`, `R`. The mass is arbitrary (line 2288); in the Ising model `b = -lam > 0`, which is `IsFerroParam ⊤ (-lam)`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- **Slow variation** (e.crit.slow, line 2292; a display without a number). Paper: "So we may assume that in the weak region `|R ∂_R log g_R| ≤ 1/8`, `α y_R - ρ_R ≥ 5/4`, `α y_R + ρ_R ≤ 7/4`. So `g_r` and `g_R` differ at most by the
factor `(R/r)^{1/8}` if the law is weak on `[r,R]`."

Form. For lengths `R ≥ R_*`; the paper uses it only there. `g_R > 0` and the differentiability are asserted, and the convergence of the series in `ρ_R`. -/
def SlowVariation.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    (∀ R : ℝ, K.Rstar ≤ R → IsWeak K ε g lam R →
      ShapeSeriesConverge ε g lam R ∧ 0 < runningCoupling ε g lam R ∧ DifferentiableAt ℝ (runningCoupling ε g lam) R ∧
      |R * deriv (fun S => Real.log (runningCoupling ε g lam S)) R| ≤ 1 / 8 ∧
      5 / 4 ≤ alphaExp ε * runningMass ε g lam R - massLoop ε g lam R ∧
      alphaExp ε * runningMass ε g lam R + massLoop ε g lam R ≤ 7 / 4) ∧
    ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Set.Icc r R) →
      runningCoupling ε g lam r ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R ∧
      runningCoupling ε g lam R ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g lam r

/-- **Lemma 8.1, Growth of an insertion** (`l.crit.response`, line 2306). Paper: "Let the law be weak on `[r,R₁]`, where `R_* ≤ r < R₁`. Then `c ≤ θ_{r,r} ≤ C`, and for every `R ∈ [r,R₁]`
`R ∂_R log θ_{r,R} = α y_R + ρ_R - ι_R`, `0 ≤ ι_R ≤ C g_R`, `∫ (1 + |z₁-z₂|²) dμ_{2,R}' ≤ C g_R θ_{r,R}`, `∫ dμ_{3,R}' ≤ C g_R² θ_{r,R}`, `∑ₓ |x|² G_R'(x) ≤ C R² θ_{r,R} χ_R`."

Form.
* The conditions under which the primed objects are the paper's, `InsertionSeriesConverge` and `χ_R' > 0`, are asserted. So `θ_{r,R} > 0`, and its logarithm is that of a positive number.
* `R ∂_R F = c` is `HasDerivAt F (R⁻¹ c) R`, a derivative from both sides also at `R = r` and `R = R₁`: the insertion at the fixed length `r` is defined for every length `R` with `χ_R < ∞`.
* The series are those of nonnegative terms; their convergence is asserted.
* `r = R₁` is allowed (the paper has `r < R₁`): the bounds at `R = r` are proved there without the interval, and Sections 13 and 14 use the lemma for laws that are weak on `[r,R]`, `r ≤ R`.
* `z₁ - z₂` are the first two of the four points; by symmetry any two are meant. -/
def InsertionGrowth.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ r R₁ : ℝ, K.Rstar ≤ r → r ≤ R₁ → WeakOn K ε g lam (Set.Icc r R₁) →
      (c ≤ response ε g lam r r ∧ response ε g lam r r ≤ C) ∧
      ∀ R ∈ Set.Icc r R₁,
        InsertionSeriesConverge ε g lam R (flowKernel ε r) ∧ 0 < insertedChi ε g lam R (flowKernel ε r) ∧
        HasDerivAt (fun S => Real.log (response ε g lam S r))
          (R⁻¹ * (alphaExp ε * runningMass ε g lam R + massLoop ε g lam R - insertedMassLoop ε g lam R r)) R ∧
        0 ≤ insertedMassLoop ε g lam R r ∧ insertedMassLoop ε g lam R r ≤ C * runningCoupling ε g lam R ∧
        (Summable (fun x : PinnedFamily Site 4 =>
            insertedShapeWeight ε g lam R (flowKernel ε r) x.1 * (1 + ‖scaledSite R (x.1 0) - scaledSite R (x.1 1)‖ ^ 2)) ∧
          shapeIntegral R (insertedShapeWeight ε g lam R (flowKernel ε r)) (fun z : Fin 4 → Space => 1 + ‖z 0 - z 1‖ ^ 2) ≤
            C * runningCoupling ε g lam R * response ε g lam R r) ∧
        (Summable (fun x : PinnedFamily Site 6 => insertedShapeWeight ε g lam R (flowKernel ε r) x.1) ∧
          shapeMass (insertedShapeWeight ε g lam R (flowKernel ε r) : (Fin 6 → Site) → ℝ) ≤ C * runningCoupling ε g lam R ^ 2 * response ε g lam R r) ∧
        (Summable (fun x : Site => siteNorm x ^ 2 * insertedCumulant ε g lam R (flowKernel ε r) (![0, x] : Fin 2 → Site)) ∧
          ∑' x : Site, siteNorm x ^ 2 * insertedCumulant ε g lam R (flowKernel ε r) (![0, x] : Fin 2 → Site) ≤
            C * R ^ 2 * response ε g lam R r * cutChi ε g lam R)

/-- **The lower bound of the response** (line 2322; a sentence without a number, used at lines 2465, 4971, 5122). Paper: "For small `g_w` we have `ι_R ≤ 1/4`. So by (e.crit.slow) the rate in (e.crit.theta) is at least one, and `θ_{r,R} ≥ cR/r`."

Form. The rate is `α y_R + ρ_R - ι_R`. By (e.crit.slow) it is also at most `7/4`; this gives the upper bound `θ_{r,R} ≤ C(R/r)^{7/4}`, which is used at line 4971 with the exponent 2 and is added here. -/
def ResponseLowerBound.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Set.Icc r R) →
      InsertionSeriesConverge ε g lam R (flowKernel ε r) ∧
      insertedMassLoop ε g lam R r ≤ 1 / 4 ∧
      1 ≤ alphaExp ε * runningMass ε g lam R + massLoop ε g lam R - insertedMassLoop ε g lam R r ∧
      c * (R / r) ≤ response ε g lam R r ∧ response ε g lam R r ≤ C * (R / r) ^ (7 / 4 : ℝ)

/-- **Lemma 8.2(i), Insertion and bare mass** (`l.crit.mass`, line 2360). Paper: "Let the law be weak on `[R_*,R]`. If `g < ∞`, then `c (1+g)⁻¹ θ_{R_*,R} ≤ -∂_λ log χ_R ≤ C θ_{R_*,R}`."

Form. `c`, `C` depend on `R_*` (line 2378). The differentiability of `χ_R` in the mass and `χ_R > 0` are asserted. -/
def InsertionAndMass.partQuartic.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → g < ⊤ →
    ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
      InsertionSeriesConverge ε g lam R (flowKernel ε K.Rstar) ∧ DifferentiableAt ℝ (fun l => cutChi ε g l R) lam ∧
      c * (1 + g.toReal)⁻¹ * response ε g lam R K.Rstar ≤ -deriv (fun l => Real.log (cutChi ε g l R)) lam ∧
      -deriv (fun l => Real.log (cutChi ε g l R)) lam ≤ C * response ε g lam R K.Rstar

/-- **Lemma 8.2(ii), Insertion and bare mass** (`l.crit.mass`, line 2360, with e.crit.ising). Paper: "If `g = ∞`, then `c θ_{R_*,R} ≤ b ∂_b log χ_R ≤ C (1 + θ_{R_*,R} + ∫_{R_*}^R θ_{r,R} dr/r)`."

Form. `b = -lam`, so `b ∂_b = lam ∂_lam`. `c`, `C` depend on `R_*`. The integral converges; this is asserted. -/
def InsertionAndMass.partIsing.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ lam : ℝ, lam < 0 →
    ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε ⊤ lam (Set.Icc K.Rstar R) →
      (∀ r ∈ Set.Icc K.Rstar R, InsertionSeriesConverge ε ⊤ lam R (flowKernel ε r)) ∧ DifferentiableAt ℝ (fun l => cutChi ε ⊤ l R) lam ∧
      IntervalIntegrable (fun r => response ε ⊤ lam R r / r) volume K.Rstar R ∧
      c * response ε ⊤ lam R K.Rstar ≤ lam * deriv (fun l => Real.log (cutChi ε ⊤ l R)) lam ∧
      lam * deriv (fun l => Real.log (cutChi ε ⊤ l R)) lam ≤ C * (1 + response ε ⊤ lam R K.Rstar + ∫ r in K.Rstar..R, response ε ⊤ lam R r / r)

end Phi44Eps
