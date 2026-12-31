module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The size of the running coupling: (e.crit.ginveq), (e.crit.ginv)

Paper `paper/phi44eps.tex`, lines 2608–2618. "Let the law be weak on `[R_*,R₁]`, at any mass. For `R ∈ [R_*,R₁]`" the two displays hold. Every bound at `R` needs only that the law is weak on `[R_*,R]`, so `R₁ = R` in Lean.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Phi44Eps

/-- The number `(1 - e^{-εT})/ε` of (e.crit.ginv), "with `T` in place of `(1-e^{-εT})/ε` if `ε = 0`" (line 2613). -/
noncomputable def inverseCouplingGrowth (ε T : ℝ) : ℝ := if ε = 0 then T else (1 - Real.exp (-(ε * T))) / ε

/-- **The equation of the inverse coupling** (e.crit.ginveq, line 2610; a display without a number). Paper: "`R ∂_R (1/g_R) = -ε/g_R + β_R + O(g_R)`, and `β_R + O(g_R)` lies between two positive absolute constants."

Form. `O(g_R)` is a number of absolute value at most `C g_R`, `C` absolute. It holds at every length `R ≥ R_*` at which the law is weak. The second sentence is `c ≤ β_R - C g_R` and `β_R + C g_R ≤ C'`. -/
def InverseCouplingEquation.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ c > (0 : ℝ), ∃ C C' : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ R : ℝ, K.Rstar ≤ R → IsWeak K ε g lam R →
      0 < runningCoupling ε g lam R ∧ DifferentiableAt ℝ (fun S => (runningCoupling ε g lam S)⁻¹) R ∧
      |R * deriv (fun S => (runningCoupling ε g lam S)⁻¹) R - (-(ε / runningCoupling ε g lam R) + runningBeta ε g lam R)| ≤ C * runningCoupling ε g lam R ∧
      c ≤ runningBeta ε g lam R - C * runningCoupling ε g lam R ∧ runningBeta ε g lam R + C * runningCoupling ε g lam R ≤ C'

/-- **The size of the coupling** (e.crit.ginv, line 2615; a display without a number). Paper: "We integrate from `R_*`, where `g_{R_*}` is comparable to `min(g,1)` by Theorem 7.8. With `T := log(R/R_*)` …
`c (e^{-εT}/min(g,1) + (1-e^{-εT})/ε) ≤ 1/g_R ≤ C (e^{-εT}/min(g,1) + (1-e^{-εT})/ε)`. So `g_R ≤ C max(ε, 1/(1+T))` for every coupling `g`."

Form.
* The lower bound of `1/g_R` and the last bound have absolute constants, because `g_{R_*} ≤ C min(g,1)` has one.
* In the upper bound of `1/g_R` the first term has the constant `CR`, which depends on `R_*`, because in `c min(g,1) ≤ g_{R_*}` the number `c` depends on `R_*` (Theorem 7.8(ii)). The second term has an absolute constant: it comes from `β_R + O(g_R) ≤ C`.
  This is what the integration gives. It implies the bound of the paper with the constant `max(C, CR)`, and it gives `g_R ≥ cε` with an absolute `c` at late lengths, which Lemma 10.4 (`l.fix.late`, line 3433) needs for weak laws at any mass. -/
def CouplingSize.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ CR : ℝ, ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
      let T := Real.log (R / K.Rstar)
      0 < runningCoupling ε g lam R ∧
      c * (Real.exp (-(ε * T)) / (min g 1).toReal + inverseCouplingGrowth ε T) ≤ (runningCoupling ε g lam R)⁻¹ ∧
      (runningCoupling ε g lam R)⁻¹ ≤ CR * (Real.exp (-(ε * T)) / (min g 1).toReal) + C * inverseCouplingGrowth ε T ∧
      runningCoupling ε g lam R ≤ C * max ε (1 / (1 + T))

/-! ### Checks -/

/-- `(1 - e^{-εT})/ε ≥ 0` for `ε ≥ 0`, `T ≥ 0`. -/
theorem inverseCouplingGrowth_nonneg {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) : 0 ≤ inverseCouplingGrowth ε T := by
  unfold inverseCouplingGrowth
  split_ifs
  · exact hT
  · exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε hT)))) hε

/-- The two constants of the upper bound can be replaced by their maximum: this is the form of the paper. -/
theorem upper_bound_with_one_constant {a b C C' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : C' * a + C * b ≤ max C C' * (a + b) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)

end Phi44Eps
