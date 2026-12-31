module

public import Phi44Eps.Defs.Core.Running
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Late lengths and the weights of the comparison

Paper `paper/phi44eps.tex`, lines 3425–3430 (the lengths `R_g'` and `R_g`), 3451 (the window `1 ≤ R < S`) and 3462–3470 (weights, `‖F‖_w`, the number `𝓘`).

* `earlyLateLength Rstar ε g` is `R_g'`: the formula (e.Rg) with `C₀ = 2`. `lateLength Rstar ε g` of the core is `R_g`, with `C₀ = 3`.
* `S : ℝ≥0∞` with `1 < S ≤ ∞` is the end of the window. `lengthWindow S` is the set of the real numbers `R` with `1 ≤ R < S`.
* A quantity that depends on `R` is measured by a function `F : ℝ → ℝ≥0∞`: the absolute value of a number, the norm of a measure or of a form. So `‖F‖_w` is
  `weightedSup S w F`, a supremum in `ℝ≥0∞`, which has no junk value.
-/

@[expose] public noncomputable section

open Set
open scoped ENNReal

namespace Phi44Eps

/-- The length `R_g'`: the length (e.Rg) with `C₀ = 2` (line 3425). -/
def earlyLateLength (Rstar ε : ℝ) (g : ℝ≥0∞) : ℝ := lateLengthWith 2 Rstar ε g

/-- The window `{R : 1 ≤ R < S}` of the comparison, for `1 < S ≤ ∞` (line 3448). -/
def lengthWindow (S : ℝ≥0∞) : Set ℝ := {R | 1 ≤ R ∧ ENNReal.ofReal R < S}

/-- A weight (e.fix.weight, line 3462): a bounded continuous function `w : [1,S) → (0,∞)` with `r/R ≤ w(R)/w(r) ≤ (R/r)^θ` for `1 ≤ r ≤ R < S`. -/
structure IsComparisonWeight (θ : ℝ) (S : ℝ≥0∞) (w : ℝ → ℝ) : Prop where
  /-- `w` is positive on the window. -/
  pos : ∀ R ∈ lengthWindow S, 0 < w R
  /-- `w` is bounded on the window. -/
  bounded : ∃ B : ℝ, ∀ R ∈ lengthWindow S, w R ≤ B
  /-- `w` is continuous on the window. -/
  continuousOn : ContinuousOn w (lengthWindow S)
  /-- `r/R ≤ w(R)/w(r)`. -/
  div_le : ∀ r ∈ lengthWindow S, ∀ R ∈ lengthWindow S, r ≤ R → r / R ≤ w R / w r
  /-- `w(R)/w(r) ≤ (R/r)^θ`. -/
  le_rpow : ∀ r ∈ lengthWindow S, ∀ R ∈ lengthWindow S, r ≤ R → w R / w r ≤ (R / r) ^ θ

/-- `‖F‖_w = sup_{1 ≤ R < S} w(R) ‖F(R)‖` (line 3465), for the function `F` that gives the norm at the length `R`. -/
def weightedSup (S : ℝ≥0∞) (w : ℝ → ℝ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ := ⨆ R ∈ lengthWindow S, ENNReal.ofReal (w R) * F R

/-- The number `𝓘 = w(1)(dist₁ + ε²) + sup_{1 ≤ R < S} w(R) R/S` (e.fix.initial, line 3467), where `d₁` is the value of `dist₁`. For `S = ∞` the quotient `R/S` is `0`. -/
def comparisonInitial (ε : ℝ) (S : ℝ≥0∞) (w : ℝ → ℝ) (d₁ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (w 1) * (d₁ + ENNReal.ofReal (ε ^ 2)) + weightedSup S w fun R => ENNReal.ofReal R / S

/-! ### Checks -/

theorem lengthWindow_top : lengthWindow ⊤ = Ici 1 := by
  ext R
  simp [lengthWindow]

theorem one_mem_lengthWindow {S : ℝ≥0∞} (hS : 1 < S) : (1 : ℝ) ∈ lengthWindow S := by
  simpa [lengthWindow] using hS

/-- `R_g = R_g' exp((1/ε)(log(1/ε) + log₊(ε/min(g,1))))`. -/
theorem lateLength_eq_mul (Rstar ε : ℝ) (g : ℝ≥0∞) :
    lateLength Rstar ε g = Real.exp (1 / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal))) * earlyLateLength Rstar ε g := by
  simp only [lateLength, earlyLateLength, lateLengthWith]
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

private theorem rpow_neg_le_exp {ε m a : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hm : 0 ≤ m) (ha : a ≤ m) (p : ℝ) (hp : 0 ≤ p) :
    ε ^ (-a) ≤ Real.exp (m * (Real.log (1 / ε) + p)) := by
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rw [Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.mpr ?_
  have h2 : Real.log ε * -a = a * Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
  rw [h2]
  calc a * Real.log (1 / ε) ≤ m * Real.log (1 / ε) := mul_le_mul_of_nonneg_right ha hlog
    _ ≤ m * (Real.log (1 / ε) + p) := mul_le_mul_of_nonneg_left (by linarith) hm

/-- (e.fix.wait, line 3427): `R_g' ≥ ε⁻⁴` and `R_g ≥ ε^{-2-2/θ} R_g'` for small `ε`, where `θ > 0` is the exponent of the weights. It is enough that `ε ≤ 1/2`,
`(2 + 2/θ) ε ≤ 1` and `R_* ≥ 1`. -/
theorem waiting_lengths {θ ε Rstar : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (h2 : (2 + 2 / θ) * ε ≤ 1) (hR : 1 ≤ Rstar) (g : ℝ≥0∞) :
    ε ^ (-4 : ℝ) ≤ earlyLateLength Rstar ε g ∧ ε ^ (-(2 + 2 / θ)) * earlyLateLength Rstar ε g ≤ lateLength Rstar ε g := by
  have hp : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  have hpos : 0 ≤ earlyLateLength Rstar ε g := mul_nonneg (by linarith) (Real.exp_pos _).le
  constructor
  · have h := rpow_neg_le_exp (m := 2 / ε) (a := 4) h0 (by linarith) (by positivity) (by rw [le_div_iff₀ h0]; linarith) _ hp
    exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le hR)
  · rw [lateLength_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (rpow_neg_le_exp (m := 1 / ε) h0 (by linarith) (by positivity) (by rw [le_div_iff₀ h0]; exact h2) _ hp) hpos

end Phi44Eps
