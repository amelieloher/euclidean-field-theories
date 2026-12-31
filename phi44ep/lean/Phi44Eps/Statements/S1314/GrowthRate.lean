module

public import Phi44Eps.Statements.S1314.Exits

/-!
# The response to a quadratic term, its growth rate and the specific heat

Paper `paper/phi44eps.tex`, lines 5037–5442: Proposition 14.1 (`p.therm.third`), the product formula e.therm.product (line 5250), Proposition 14.4 (`p.therm.nu`), Proposition 14.5 (`p.therm.heat`).

`θ_{r,R}` at the mass `λ` is `response ε g lam R r`: first the length `R` of the law, then the length `r` of the insertion.

Order of the constants. Line 5045: "The largest coupling `g_w` of the weak region is small. The upper bounds for it that we need contain only constants that do not depend on `R_*`". So `g_w` is chosen before
`R_*`, as in `ForStaticConstants`. The constants of Proposition 14.1 and of the product formula, which lead to such bounds, stand before `ForStaticConstants`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-- **The response through the law at the length `R` alone** (e.therm.explicit, line 5056; a display without a number, used in Step 1 of the proof of Proposition 14.4). Paper: "Proposition 7.1, applied to the inserted term `𝓑_r` and summed over
space, also expresses the response by the law at the length `R` alone: `θ_{r,R} = α d_r χ_R - (1/(2χ_R)) ∑_{x,y,z} Q_r(y,z) V₂(0,x,y,z)`."

Form. No smallness and no relation between `r` and `R` is needed. The range of `ε` is that of Section 7. The series is asserted to converge absolutely. -/
def ResponseFormula.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 10), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R : ℝ, 0 < r → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    (Summable fun p : PinnedFamily Site 2 × Site × Site =>
      flowKernel ε r (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)) ∧
    response ε g lam R r = alphaExp ε * cutMass ε r * cutChi ε g lam R -
      1 / (2 * cutChi ε g lam R) * ∑' p : PinnedFamily Site 2 × Site × Site,
        flowKernel ε r (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)

/-- **Proposition 14.1, The coefficient of the response** (`p.therm.third`, line 5063), e.therm.third. Paper: "Let `0 < g ≤ ∞` and let the law be weak on `[r,R]`, where `r ≥ R_*`. Then
`R ∂_R log(θ_{r,R}/χ_R) = -⅓ β_R g_R + O(g_R² + g_R r/R)`."

Form. The function `ρ ↦ log(θ_{r,ρ}/χ_ρ)` is differentiable at `ρ = R`, with the derivative `D/R`. `θ_{r,R} > 0` and `χ_R > 0` are asserted, since the logarithm in Lean has the value `log|x|` for `x < 0`. -/
def ResponseCoefficient.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Set.Icc r R) →
      0 < response ε g lam R r ∧ 0 < cutChi ε g lam R ∧
      ∃ D : ℝ, HasDerivAt (fun ρ => Real.log (response ε g lam ρ r / cutChi ε g lam ρ)) (D / R) R ∧
        |D + 1 / 3 * runningBeta ε g lam R * runningCoupling ε g lam R| ≤ C * (runningCoupling ε g lam R ^ 2 + runningCoupling ε g lam R * (r / R))

/-- **Responses multiply** (e.therm.product, line 5250; a display without a number, used by the proof of Proposition 14.4). Paper: "Let the law be weak on `[R_*,R₁)`, and let `R_* ≤ r₀ ≤ r ≤ R < R₁`. … Therefore
`θ_{r₀,R} = (θ_{r₀,r} θ_{r,R}/θ_{r,r}) (1 + O(sup_{r ≤ r' ≤ R} g_{r'}))`."

Form. The bound holds with every upper bound `G` of the couplings on `[r,R]` in place of the supremum, which is the same statement. The interval is `[R_*,R]`, closed: the paper's version for `[R_*,R₁)`
is the case `R < R₁`, and the closed one follows by continuity (line 5169). -/
def ResponseProduct.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r₀ r R : ℝ, K.Rstar ≤ r₀ → r₀ ≤ r → r ≤ R →
      WeakOn K ε g lam (Set.Icc K.Rstar R) →
        0 < response ε g lam r r₀ ∧ 0 < response ε g lam R r ∧ 0 < response ε g lam r r ∧
        ∀ G : ℝ, (∀ r' ∈ Set.Icc r R, runningCoupling ε g lam r' ≤ G) →
          |response ε g lam R r₀ / (response ε g lam r r₀ * response ε g lam R r / response ε g lam r r) - 1| ≤ C * G

/-- **Proposition 14.4, The growth rate** (`p.therm.nu`, line 5259), e.therm.nu and e.therm.growth. Paper: "For every `0 < ε < ε_*` there is a number `ν` with `1/ν = α - ε/3 + O(ε²)` and the following property. For all `g₀ > 0` and
`η > 0` there is `C < ∞`, depending on `ε`, `g₀` and `η`, such that `C⁻¹ (R/r)^{1/ν-η} ≤ θ_{r,R} ≤ C (R/r)^{1/ν+η}`, `R_* ≤ r ≤ R < R₁`, for every `g ∈ [g₀,∞]` and every mass for which the law is weak on `[R_*,R₁)`."

Form.
* The law is weak on the closed interval `[R_*,R]`. This contains the paper's statement (`R < R₁`), and it is the form that the proof of Theorem E uses, at `R = R_t`. It follows from the paper's one by continuity in `R`: `R ∂_R log θ_{r,R}` is bounded.
* `ν > 0` is asserted (it follows from the first bound for small `ε`).
* The constant of `O(ε²)` is chosen after `δ`, `g_w`, `R_*` and before `ε_*`, like the constants of Theorem A, which the proof uses.
* `ν` is quantified here and not the number `exponentNu ε` of Theorem E: that one is the limit of `log χ(λ_c+t)/log(1/t)`, divided by `α`, for `g = 1`, and its existence is proved from this proposition. The bounds determine `ν`, since weak laws exist on
  `[R_*,∞)`; Theorem E is the only later statement that uses `ν`, and its proof shows `ν = exponentNu ε`. -/
def GrowthRate.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ Cnu : ℝ, ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∃ ν : ℝ, 0 < ν ∧ |1 / ν - (alphaExp ε - ε / 3)| ≤ Cnu * ε ^ 2 ∧
      ∀ g₀ : ℝ≥0∞, 0 < g₀ → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
        ∀ (g : ℝ≥0∞) (lam : ℝ), g₀ ≤ g → IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
          C⁻¹ * (R / r) ^ (1 / ν - η) ≤ response ε g lam R r ∧ response ε g lam R r ≤ C * (R / r) ^ (1 / ν + η)

/-- **Proposition 14.5, The specific heat** (`p.therm.heat`, line 5317), e.therm.heat. Paper: "Let `0 < ε < ε_*` and `0 < g ≤ ∞`. There are `t₀ > 0` and `C < ∞` such that for `0 < t ≤ t₀`, with the response `θ` of the law with the mass `λ_t`,
`C⁻¹ ∫_{R_*}^{R_t} R^{-3} θ_{R_*,R}² dR/R ≤ p''(λ_t) ≤ C ∫_{R_*}^{R_t} R^{-3} θ_{R_*,R}² dR/R`. The numbers `t₀` and `C` depend on `g` only."

Form. By the last sentence `t₀` and `C` are chosen after `g` and before `ε`. The limits that define the pressure are asserted for all masses near `λ_t`, and that the pressure is twice continuously differentiable at `λ_t`; so `p''` is the second derivative of the
paper. The function under the integral is asserted to be integrable. For `g = ⊤`, `p''` is the second derivative in `b`. -/
def SpecificHeatBounds.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ g : ℝ≥0∞, 0 < g → ∃ t₀ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ lam Rt : ℝ, lam = nearCriticalMass ε g t → Rt = exitLength K.Rstar K.δ ε g t →
      (∀ᶠ l in 𝓝 lam, Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0))) ∧
      ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) lam ∧
      IntervalIntegrable (fun R => R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R) volume K.Rstar Rt ∧
      C⁻¹ * ∫ R in K.Rstar..Rt, R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R ≤ specificHeat ε g lam ∧
      specificHeat ε g lam ≤ C * ∫ R in K.Rstar..Rt, R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R

end Phi44Eps
