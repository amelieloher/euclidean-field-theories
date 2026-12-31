module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The logarithmic derivative of the product of Lee and Yang

Paper `paper/phi44eps.tex`, e.magn.LY (line 4641): the logarithm of `e^{vh²/2} ∏_j (1 + u_j h²)` is differentiated term by term. On `|s| < |h| + 1` the derivatives of the terms are at
most `2 u_j (|h| + 1)`.
-/

public section

open Set

namespace Phi44Eps.Proofs.UniformLeeYang

variable {u : ℕ → ℝ}

private theorem factor_pos (hu : ∀ j, 0 ≤ u j) (j : ℕ) (s : ℝ) : 0 < 1 + u j * s ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hu j) (sq_nonneg s))

private theorem hasDerivAt_log_factor (hu : ∀ j, 0 ≤ u j) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (1 + u j * s ^ 2)) (u j * (2 * s) / (1 + u j * s ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + u j * s ^ 2) (u j * (2 * s)) s := by
    have h2 := ((hasDerivAt_pow 2 s).const_mul (u j)).const_add 1
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h2
  exact h1.log (factor_pos hu j s).ne'

private theorem norm_factor_le (hu : ∀ j, 0 ≤ u j) (j : ℕ) {s B : ℝ} (hs : |s| ≤ B) : ‖u j * (2 * s) / (1 + u j * s ^ 2)‖ ≤ u j * (2 * B) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (factor_pos hu j s), abs_mul, abs_of_nonneg (hu j), abs_mul, abs_two]
  have h1 : 0 ≤ u j * (2 * |s|) := mul_nonneg (hu j) (mul_nonneg zero_le_two (abs_nonneg s))
  have h2 : 1 ≤ 1 + u j * s ^ 2 := le_add_of_nonneg_right (mul_nonneg (hu j) (sq_nonneg s))
  exact (div_le_self h1 h2).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs zero_le_two) (hu j))

private theorem hasDerivAt_tsum_log (hu : ∀ j, 0 ≤ u j) (hs : Summable u) (h : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j, Real.log (1 + u j * s ^ 2)) (∑' j, u j * (2 * h) / (1 + u j * h ^ 2)) h := by
  have hmem : h ∈ Ioo (-(|h| + 1)) (|h| + 1) := abs_lt.1 (lt_add_one |h|)
  have hb : Summable fun j => u j * (2 * (|h| + 1)) := hs.mul_right _
  have h0 : Summable fun j => Real.log (1 + u j * h ^ 2) := Real.summable_log_one_add_of_summable (hs.mul_right _)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun j s => Real.log (1 + u j * s ^ 2)) (g' := fun j s => u j * (2 * s) / (1 + u j * s ^ 2)) hb isOpen_Ioo
    isPreconnected_Ioo (fun j s _ => hasDerivAt_log_factor hu j s) (fun j s hs => norm_factor_le hu j (abs_le.2 ⟨hs.1.le, hs.2.le⟩)) hmem h0 hmem

/-- The logarithmic derivative of `e^{vh²/2} ∏ (1 + u_j h²)` (e.magn.LY). -/
theorem hasDerivAt_log_product (v : ℝ) (hu : ∀ j, 0 ≤ u j) (hs : Summable u) (h : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (Real.exp (v * s ^ 2 / 2) * ∏' j, (1 + u j * s ^ 2))) (h * (v + ∑' j, 2 * u j / (1 + u j * h ^ 2))) h := by
  have e (s : ℝ) : Real.log (Real.exp (v * s ^ 2 / 2) * ∏' j, (1 + u j * s ^ 2)) = v * s ^ 2 / 2 + ∑' j, Real.log (1 + u j * s ^ 2) := by
    rw [← Real.rexp_tsum_eq_tprod (fun j => factor_pos hu j s) (Real.summable_log_one_add_of_summable (hs.mul_right _)), ← Real.exp_add, Real.log_exp]
  simp only [e]
  have h2 : HasDerivAt (fun s : ℝ => v * s ^ 2 / 2) (h * v) h := by
    refine (((hasDerivAt_pow 2 h).const_mul v).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  refine (h2.add (hasDerivAt_tsum_log hu hs h)).congr_deriv ?_
  rw [mul_add, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun j => by ring

end Phi44Eps.Proofs.UniformLeeYang
