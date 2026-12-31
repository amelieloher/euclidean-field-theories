module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs

/-!
# Theorem H: the value of the exponent (`t.value`, paper lines 397–412)
-/

@[expose] public section

open MeasureTheory

namespace Phi44Eps

/-- **Theorem H** (`t.value`, line 397, "The value of the exponent").

Paper: "As `ε ↓ 0` the exponent `z(ε) = α + γ(ε)` of Theorem G satisfies `z(ε) = α + γ₂ε² + O(ε²/log(1/ε))`, where, with `q₃ = −q₁ − q₂`,
`γ₂ = (4π⁴/9) ∬ exp(−|q₁|^{3/2} − |q₂|^{3/2} − |q₃|^{3/2})/(|q₁|^{3/2}|q₂|^{3/2}|q₃|^{3/2}) dq₁dq₂/(2π)⁶ = 0.0463…`."

Form of the statement.
* `γ₂ = gammaTwo` is the literal integral, which converges absolutely.
* "`0.0463…`" gives the first digits of the decimal expansion: `0.0463 ≤ γ₂ < 0.0464`. (The value is `0.046302…`, line 8080.)
* `z(ε) = dynamicExponent ε = alphaExp ε + mobilityExponent ε` with the exponent of Theorem G, and `MobilityExponentWellDefined ε` says that it
  is the paper's (rule J).
* The constant `C` of `O(·)` is absolute (line 166): it is chosen before `ε`. `ε₁ < 1`, so `log(1/ε) > 0`. -/
def DynamicExponentValue.Stmt : Prop :=
  Integrable gammaTwoIntegrand ∧ 0.0463 ≤ gammaTwo ∧ gammaTwo < 0.0464 ∧
  ∃ C > (0 : ℝ), ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₁,
    MobilityExponentWellDefined ε ∧
    |dynamicExponent ε - (alphaExp ε + gammaTwo * ε ^ 2)| ≤ C * (ε ^ 2 / Real.log (1 / ε))

end Phi44Eps
