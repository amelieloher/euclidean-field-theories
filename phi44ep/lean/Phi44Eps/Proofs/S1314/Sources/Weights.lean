module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Proofs.S1314.Sources.Rates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The weights for the bounds of the linear equation

Paper `paper/phi44eps.tex`, line 3154 and lines 5176–5192. The factors `(R/r)^α/θ_{r,R}` and `(R/r)^α/(θ_{r,R} g_R)` grow at most like a small power of `R`, so the bounds e.src.gap and e.src.all may be multiplied by them.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

variable {η c C ε : ℝ} {g : ℝ≥0∞} {lam r R₁ : ℝ}

/-- `(R/r)^α/θ_{r,R}`. -/
@[expose] noncomputable def ratio (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ) : ℝ := (R / r) ^ alphaExp ε / response ε g lam R r

theorem RateData.ratio_pos {R : ℝ} (H : RateData η c C ε g lam r R) : 0 < ratio ε g lam r R :=
  div_pos (Real.rpow_pos_of_pos (div_pos (one_pos.trans_le (H.one_le.trans H.le)) (one_pos.trans_le H.one_le)) _) H.response_pos

theorem RateData.mul_ratio {R : ℝ} (H : RateData η c C ε g lam r R) : ratio ε g lam r R * (r / R) ^ alphaExp ε = (response ε g lam R r)⁻¹ := by
  have hr := one_pos.trans_le H.one_le
  have hR := one_pos.trans_le (H.one_le.trans H.le)
  rw [ratio, div_mul_eq_mul_div, ← Real.mul_rpow (div_pos hR hr).le (div_pos hr hR).le, div_mul_div_comm, mul_comm r R, div_self (mul_pos hR hr).ne', Real.one_rpow, one_div]

private theorem hasDerivAt_log_ratio {R : ℝ} (H : ∀ R ∈ Ico r R₁, RateData η c C ε g lam r R) (hR : R ∈ Ico r R₁) (hnhds : ∀ S ∈ Ico r R₁, 0 < S) :
    HasDerivAt (fun S => alphaExp ε * (Real.log S - Real.log r) - Real.log (response ε g lam S r)) (R⁻¹ * (alphaExp ε - responseRate ε g lam r R)) R := by
  refine ((((Real.hasDerivAt_log (hnhds R hR).ne').sub_const (Real.log r)).const_mul (alphaExp ε)).sub (H R hR).response_rate).congr_deriv ?_
  ring

/-- The two weights grow slowly. -/
theorem ratio_growth (H : ∀ R ∈ Ico r R₁, RateData η c C ε g lam r R) {r' R : ℝ} (hr' : r ≤ r') (hR : r' ≤ R) (hR₁ : R < R₁) {κ : ℝ} (hκ : 2 * η ≤ κ) (hη : 0 ≤ η) :
    ratio ε g lam r R ≤ (R / r') ^ κ * ratio ε g lam r r' ∧ ratio ε g lam r R * (runningCoupling ε g lam R)⁻¹ ≤ (R / r') ^ κ * (ratio ε g lam r r' * (runningCoupling ε g lam r')⁻¹) := by
  have hrr : r ∈ Ico r R₁ := ⟨le_rfl, (hr'.trans hR).trans_lt hR₁⟩
  have hr0 : 0 < r := one_pos.trans_le (H r hrr).one_le
  have hr0' := hr0.trans_le hr'
  have mem {S : ℝ} (hS : S ∈ Icc r' R) : S ∈ Ico r R₁ := ⟨hr'.trans hS.1, hS.2.trans_lt hR₁⟩
  have hpos (S : ℝ) (hS : S ∈ Ico r R₁) : 0 < S := hr0.trans_le hS.1
  have hexp {S : ℝ} (hS : S ∈ Ico r R₁) : ratio ε g lam r S = Real.exp (alphaExp ε * (Real.log S - Real.log r) - Real.log (response ε g lam S r)) := by
    rw [ratio, Real.exp_sub, Real.exp_log (H S hS).response_pos, ← Real.log_div (hpos S hS).ne' hr0.ne', Real.rpow_def_of_pos (div_pos (hpos S hS) hr0), mul_comm]
  have hq : 1 ≤ R / r' := (one_le_div hr0').2 hR
  have hrate (S : ℝ) (hS : S ∈ Icc r' R) := abs_le.1 (H S (mem hS)).rate_le
  constructor
  · have h1 := le_rpow_of_rate (F := fun S => Real.exp (alphaExp ε * (Real.log S - Real.log r) - Real.log (response ε g lam S r))) (v := fun S => alphaExp ε - responseRate ε g lam r S) (η := κ) hr0' hR (fun S _ => Real.exp_pos _)
      (fun S hS => by simpa only [Real.log_exp] using hasDerivAt_log_ratio H (mem hS) hpos) fun S hS => by linarith [(hrate S hS).1]
    rwa [← hexp (mem ⟨hR, le_rfl⟩), ← hexp (mem ⟨le_rfl, hR⟩)] at h1
  · choose! v hv hv' using fun S (hS : S ∈ Ico r R₁) => (H S hS).coupling_rate
    have e {S : ℝ} (hS : S ∈ Ico r R₁) : ratio ε g lam r S * (runningCoupling ε g lam S)⁻¹ = Real.exp (alphaExp ε * (Real.log S - Real.log r) - Real.log (response ε g lam S r) - Real.log (runningCoupling ε g lam S)) := by
      rw [Real.exp_sub _ (Real.log (runningCoupling ε g lam S)), ← hexp hS, Real.exp_log (H S hS).coupling_pos, div_eq_mul_inv]
    have h1 := le_rpow_of_rate (F := fun S => Real.exp (alphaExp ε * (Real.log S - Real.log r) - Real.log (response ε g lam S r) - Real.log (runningCoupling ε g lam S))) (v := fun S => alphaExp ε - responseRate ε g lam r S - v S) (η := κ) hr0' hR
      (fun S _ => Real.exp_pos _)
      (fun S hS => by
        simp only [Real.log_exp]
        refine ((hasDerivAt_log_ratio H (mem hS) hpos).sub (hv' S (mem hS))).congr_deriv ?_
        ring) fun S hS => by linarith [(hrate S hS).1, (abs_le.1 (hv S (mem hS))).1]
    rwa [← e (mem ⟨hR, le_rfl⟩), ← e (mem ⟨le_rfl, hR⟩)] at h1

/-- The bounds with a larger constant. -/
theorem bounds_mono {l₀ l₁ : ℕ} {c C C' R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s) (hR₀ : 0 < R₀) (hC : C ≤ C') : LinearEquationBounds l₀ l₁ c C' R₀ R₁ gbar a z s := by
  have h1 {R : ℝ} (hR : R₀ ≤ R) : ENNReal.ofReal (C * (R₀ / R) ^ c) ≤ ENNReal.ofReal (C' * (R₀ / R) ^ c) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_pos hR₀ (hR₀.trans_le hR)).le _))
  exact ⟨fun R hR hR' l hl hl' => (H.gap R hR hR' l hl hl').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)),
    fun R hR hR' => (H.all R hR hR').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl))⟩

/-- A bound for the supremum with weights at most one. -/
theorem iSup_weight_le {c R₀ R : ℝ} (hc : 0 ≤ c) (hR₀ : 0 < R₀) {f : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (h : ∀ r ∈ Icc R₀ R, f r ≤ M) : ⨆ r ∈ Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * f r ≤ M := by
  refine iSup₂_le fun r hr => (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)).trans (h r hr)
  have hr0 := hR₀.trans_le hr.1
  exact Real.rpow_le_one (div_pos hr0 (hr0.trans_le hr.2)).le ((div_le_one (hr0.trans_le hr.2)).2 hr.2) hc

end Phi44Eps.Proofs.SourceFlow
