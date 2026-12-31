module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lemma 19.2: the constant `γ₂` (`l.upper.constant`, paper, lines 8031–8081)

`γ₂` is `gammaTwo` of `P1b/DynamicExponentDefs`, the literal integral e.gamma2 (line 406); the lemma does not use Theorem H, where the paper displays this formula. The lemma has three parts that are used at different places:
`partSingle` (e.upper.single; again in Section 20, line 9154), `partLog` (e.upper.log; Lemma 19.7), and `partValue` (`γ₂ < ∞` and e.upper.double; Theorem H, line 8782). The three constants `C` are absolute.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44Eps

/-- The integrand of e.upper.single (line 8035) as a function of `q₂`: `e^{-|q₂|^α}/(|q₂|^α |q₁+q₂|^α)`. -/
def singleIntegrand (α : ℝ) (q₁ q₂ : Space) : ℝ := Real.exp (-‖q₂‖ ^ α) / (‖q₂‖ ^ α * ‖q₁ + q₂‖ ^ α)

/-- The integrand of e.upper.log (line 8040): `1/(|q₁|^α |q₂|^α Σ_α²)` with `Σ_α = |q₁|^α + |q₂|^α + |q₃|^α` and `q₃ = -q₁ - q₂`. -/
def logIntegrand (α : ℝ) (q : Space × Space) : ℝ := 1 / (‖q.1‖ ^ α * ‖q.2‖ ^ α * (‖q.1‖ ^ α + ‖q.2‖ ^ α + ‖-q.1 - q.2‖ ^ α) ^ 2)

/-- The region `1 ≤ max(|q₁|,|q₂|) ≤ e^ℓ` of e.upper.log. -/
def logShell (ℓ : ℝ) : Set (Space × Space) := {q | 1 ≤ max ‖q.1‖ ‖q.2‖ ∧ max ‖q.1‖ ‖q.2‖ ≤ Real.exp ℓ}

/-- **Lemma 19.2, The constant `γ₂`** (`l.upper.constant`, line 8031), the first bound. Paper: "For `q₁,q₂ ∈ ℝ³` let `q₃ = -q₁-q₂`, and for `3/2 ≤ α ≤ 8/5` let `Σ_α = |q₁|^α+|q₂|^α+|q₃|^α`. Then
`∫_{ℝ³} e^{-|q₂|^α}/(|q₂|^α |q₁+q₂|^α) dq₂ ≤ C |q₁|^{3-2α} (1 + log₊(1/|q₁|))`, `q₁ ≠ 0`."

Form. The integral is asserted to converge (rule J). -/
def UpperConstant.partSingle.Stmt : Prop :=
  ∃ C : ℝ, ∀ α ∈ Set.Icc (3 / 2 : ℝ) (8 / 5), ∀ q₁ : Space, q₁ ≠ 0 →
    Integrable (singleIntegrand α q₁) ∧ ∫ q₂, singleIntegrand α q₁ q₂ ≤ C * ‖q₁‖ ^ (3 - 2 * α) * (1 + Real.posLog (1 / ‖q₁‖))

/-- **Lemma 19.2, The constant `γ₂`**, the integral over shells (e.upper.log, line 8040). Paper: "For every `ℓ > 0`,
`(8π⁴/9) ∬_{1 ≤ max(|q₁|,|q₂|) ≤ e^ℓ} 1/(|q₁|^α |q₂|^α Σ_α²) dq₁dq₂/(2π)⁶ ≤ (γ₂ + C(α - 3/2)) ℓ`, with equality for `α = 3/2`."

Form. The integral is asserted to converge. The constant `C` does not depend on `ℓ`. -/
def UpperConstant.partLog.Stmt : Prop :=
  ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ →
    (∀ α ∈ Set.Icc (3 / 2 : ℝ) (8 / 5), IntegrableOn (logIntegrand α) (logShell ℓ) ∧
      8 * Real.pi ^ 4 / 9 * ((∫ q in logShell ℓ, logIntegrand α q) / (2 * Real.pi) ^ 6) ≤ (gammaTwo + C * (α - 3 / 2)) * ℓ) ∧
    8 * Real.pi ^ 4 / 9 * ((∫ q in logShell ℓ, logIntegrand (3 / 2) q) / (2 * Real.pi) ^ 6) = gammaTwo * ℓ

/-- **Lemma 19.2, The constant `γ₂`**, the value (e.upper.double, line 8045). Paper: "The number `γ₂` in (e.gamma2) is finite. […] Finally,
`γ₂ = (1/9) ∫₀^∞ ∫_{|t₁-1|}^{t₁+1} t₂/(√t₁ (1 + t₁^{3/2} + t₂^{3/2})²) dt₂ dt₁ = 0.0463…`."

Form. "Finite" is the integrability of the nonnegative integrand of e.gamma2. The double integral is iterated, as in the paper; the inner integrals and the outer one are asserted to converge. "`0.0463…`" gives the first digits, `0.0463 ≤ γ₂ < 0.0464`,
as in Theorem H (`DynamicExponentValue.Stmt`). The proof gives `0.04630…` (line 8080), and the value is `0.046302…`. -/
def UpperConstant.partValue.Stmt : Prop :=
  let f : ℝ → ℝ → ℝ := fun t₁ t₂ => t₂ / (√t₁ * (1 + t₁ ^ (3 / 2 : ℝ) + t₂ ^ (3 / 2 : ℝ)) ^ 2)
  Integrable gammaTwoIntegrand ∧
  (∀ t₁ : ℝ, 0 < t₁ → IntervalIntegrable (f t₁) volume |t₁ - 1| (t₁ + 1)) ∧
  IntegrableOn (fun t₁ => ∫ t₂ in |t₁ - 1|..(t₁ + 1), f t₁ t₂) (Set.Ioi 0) ∧
  gammaTwo = 1 / 9 * ∫ t₁ in Set.Ioi (0 : ℝ), ∫ t₂ in |t₁ - 1|..(t₁ + 1), f t₁ t₂ ∧
  0.0463 ≤ gammaTwo ∧ gammaTwo < 0.0464

end Phi44Eps
