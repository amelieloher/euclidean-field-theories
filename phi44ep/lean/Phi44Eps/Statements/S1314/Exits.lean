module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S8.CriticalMass
public import Phi44Eps.Statements.S8.Insertion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The derivative in the mass, the two exits and the crossover

Paper `paper/phi44eps.tex`, lines 4855–5033: Lemma 13.4 (`l.magn.mass`), Lemma 13.5 (`l.magn.exits`), Proposition 13.6 (`p.crossover`).

`θ_{r,R}` at the mass `λ` is `response ε g lam R r` (the length `R` of the law comes before the length `r` of the insertion). `λ_t` is `nearCriticalMass ε g t` and `R_t` is
`exitLength K.Rstar K.δ ε g t`, a function of `t`; so the parts of Lemma 13.5 speak of the same length. The constants may depend on `C_w`, `δ`, `g_w`, `R_*` (line 4788) and stand before
`ε_*`; they do not depend on `ε`, `g`, `t`, `R`.

Domain. The hypothesis on the coupling is `0 < g` only. For `g = ⊤` a law that is weak at some length has `λ_t < 0`, that is `b > 0`, since otherwise the field is `0`, `χ_R = 0` and `y_R = 0`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Lemma 13.4, The derivative in the mass** (`l.magn.mass`, line 4865), e.magn.derivative. Paper: "Let `t ∈ ℝ` and `R ≥ R_*`. If the law with the mass `λ_t` is weak on `[R_*,R]`, then
`c θ_{R_*,R} ≤ -∂_t log χ_R ≤ C (θ_{R_*,R} + ∫_{R_*}^R θ_{r,R} dr/r)`."

Form. `log χ_R(λ_s)` is differentiable at `s = t`, with the derivative `-D`. The function under the integral is asserted to be integrable. -/
def MassDerivative.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c C : ℝ, 0 < c ∧ ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ t R : ℝ, K.Rstar ≤ R →
      WeakOn K ε g (nearCriticalMass ε g t) (Set.Icc K.Rstar R) →
        IntervalIntegrable (fun r => response ε g (nearCriticalMass ε g t) R r / r) volume K.Rstar R ∧
        ∃ D : ℝ, HasDerivAt (fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) R)) (-D) t ∧
          c * response ε g (nearCriticalMass ε g t) R K.Rstar ≤ D ∧
          D ≤ C * (response ε g (nearCriticalMass ε g t) R K.Rstar + ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g t) R r / r)

/-- **Lemma 13.5, The two exits** (`l.magn.exits`, line 4942), the exit length, with the sentence of line 4940. Paper: "There is an absolute `t₀ > 0` such that for `0 < |t| ≤ t₀` the law with the mass `λ_t` has an exit
length `R_t` … All laws with masses between `λ_c` and `λ_t` are weak on `[R_*,R_t]`." "There `y_R = 1 - δ` if `t > 0`, and `y_R = 1 + δ` if `t < 0`."

Form. The infimum in `exitLength` is attained: it is the first length of Proposition 8.3 (`IsExitLength`, Section 8). `R_* < R_t` is added: in the proof `y_{R_*}` "stays inside the strip for `|t| ≤ t₀`". The masses between `λ_c` and `λ_t` are `λ_s` with `s` between `0` and `t`, the ends included. -/
def NearCriticalExit.partLength.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ t₀ > (0 : ℝ), ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ t : ℝ, t ≠ 0 → |t| ≤ t₀ →
      IsExitLength K ε g (nearCriticalMass ε g t) (exitLength K.Rstar K.δ ε g t) ∧
      K.Rstar < exitLength K.Rstar K.δ ε g t ∧
      runningMass ε g (nearCriticalMass ε g t) (exitLength K.Rstar K.δ ε g t) = (if 0 < t then 1 - K.δ else 1 + K.δ) ∧
      ∀ s ∈ Set.uIcc 0 t, WeakOn K ε g (nearCriticalMass ε g s) (Set.Icc K.Rstar (exitLength K.Rstar K.δ ε g t))

/-- **Lemma 13.5** (line 4942), the relation between `t` and `R_t`. Paper: "`c |t|^{-1/2} ≤ R_t ≤ C |t|^{-1}`", and e.magn.timing: "Let `R = R_t`, and let `θ_{r,R}` be the response at the mass `λ_s` in the integrals over `s`. Then
`|∫_0^t θ_{R_*,R} ds| ≤ C` and `|∫_0^t (θ_{R_*,R} + ∫_{R_*}^R θ_{r,R} dr/r) ds| ≥ c`."

Form. The three integrals are asserted to converge. -/
def NearCriticalExit.partTiming.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ t : ℝ, t ≠ 0 → |t| ≤ t₀ → ∀ R : ℝ, R = exitLength K.Rstar K.δ ε g t →
      c * |t| ^ (-(1 / 2 : ℝ)) ≤ R ∧ R ≤ C * |t|⁻¹ ∧
      IntervalIntegrable (fun s => response ε g (nearCriticalMass ε g s) R K.Rstar) volume 0 t ∧
      (∀ s ∈ Set.uIcc 0 t, IntervalIntegrable (fun r => response ε g (nearCriticalMass ε g s) R r / r) volume K.Rstar R) ∧
      IntervalIntegrable (fun s => ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g s) R r / r) volume 0 t ∧
      |∫ s in (0 : ℝ)..t, response ε g (nearCriticalMass ε g s) R K.Rstar| ≤ C ∧
      c ≤ |∫ s in (0 : ℝ)..t, (response ε g (nearCriticalMass ε g s) R K.Rstar + ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g s) R r / r)|

/-- **Lemma 13.5** (line 4942), e.magn.exitchi and e.magn.exitM. Paper: "At the mass `λ_t`, `c R_t^α ≤ χ(λ_t) ≤ C R_t^α` for `t > 0`,
`c R_t^{-(3-α)/2} g_{R_t}^{-1/2} ≤ M(λ_t) ≤ C R_t^{-(3-α)/2} g_{R_t}^{-1/2}` for `t < 0`."

Form. `χ(λ_t) < ∞` is asserted for `t > 0`, and the limit that defines `M(λ_t)` for `t < 0`. -/
def NearCriticalExit.partObservables.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ t : ℝ, t ≠ 0 → |t| ≤ t₀ → ∀ R : ℝ, R = exitLength K.Rstar K.δ ε g t →
      (0 < t → susceptibility ε g (nearCriticalMass ε g t) 0 < ⊤ ∧
        c * R ^ alphaExp ε ≤ (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ∧
        (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ≤ C * R ^ alphaExp ε) ∧
      (t < 0 → Tendsto (magnetisation ε g (nearCriticalMass ε g t) 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g (nearCriticalMass ε g t))) ∧
        0 < runningCoupling ε g (nearCriticalMass ε g t) R ∧
        c * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g (nearCriticalMass ε g t) R ^ (-(1 / 2 : ℝ)) ≤
          spontMagnetisation ε g (nearCriticalMass ε g t) ∧
        spontMagnetisation ε g (nearCriticalMass ε g t) ≤
          C * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g (nearCriticalMass ε g t) R ^ (-(1 / 2 : ℝ)))

/-- **Proposition 13.6, Crossover** (`p.crossover`, line 4986). Paper: "There are absolute `t₀ > 0` and `C₁` such that, for `0 < t ≤ t₀` and with `ℓ = ℓ(t^{-1/α})` from (e.magn.ell),
`c t⁻¹ ℓ^{1/3 - C₁ε} ≤ χ(λ_t) ≤ C t⁻¹ ℓ^{1/3 + C₁ε}`, `c (t/g̲)^{1/2} ℓ^{1/3 - C₁ε} ≤ M(λ_{-t}) ≤ C (t/g̲)^{1/2} ℓ^{1/3 + C₁ε}`."

Form. `g̲ = min(g,1)`. `t₀ ≤ 1` is added, so that `t^{-1/α} ≥ 1`, where `ℓ` is defined. No later proof uses this statement. -/
def Crossover.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun _ => ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∃ C₁ c C : ℝ, 0 < c ∧ ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ l : ℝ, l = crossoverFactor ε g (t ^ (-(1 / alphaExp ε))) →
      susceptibility ε g (nearCriticalMass ε g t) 0 < ⊤ ∧
      c * t⁻¹ * l ^ (1 / 3 - C₁ * ε) ≤ (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ∧
      (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ≤ C * t⁻¹ * l ^ (1 / 3 + C₁ * ε) ∧
      Tendsto (magnetisation ε g (nearCriticalMass ε g (-t)) 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g (nearCriticalMass ε g (-t)))) ∧
      c * (t / (min g 1).toReal) ^ (1 / 2 : ℝ) * l ^ (1 / 3 - C₁ * ε) ≤ spontMagnetisation ε g (nearCriticalMass ε g (-t)) ∧
      spontMagnetisation ε g (nearCriticalMass ε g (-t)) ≤ C * (t / (min g 1).toReal) ^ (1 / 2 : ℝ) * l ^ (1 / 3 + C₁ * ε)

/-! ### Checks -/

/-- The exit length of Proposition 8.3(ii) at the mass `λ_t` is `exitLength`. -/
theorem IsExitLength.eq_exitLength {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {t R : ℝ} (h : IsExitLength K ε g (nearCriticalMass ε g t) R) :
    R = exitLength K.Rstar K.δ ε g t :=
  (IsLeast.csInf_eq h).symm

end Phi44Eps
