module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Response increments in a scale band

For the setting at lines 5228–5234, each increment of the response
coefficient is bounded by the square of the coupling of its own band.
This estimate also controls the corrector energy at line 5296.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Apply the right-hand inequality of (e.increment) within a single band. -/
public theorem band_increment_le {A A' R r b C g : ℝ} {w : ℝ≥0∞}
    (hr : 0 < r) (hrR : r ≤ R) (hRb : R ≤ b * r)
    (hw : w ≤ ENNReal.ofReal ((C * g * r) ^ 2))
    (hinc : A - A' ≤ ((R / r) ^ 2 - 1) * w.toReal / r ^ 2) :
    A - A' ≤ (b ^ 2 - 1) * (C * g) ^ 2 := by
  have ht₁ : 1 ≤ R / r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hrR)
  have ht₂ : R / r ≤ b := (div_le_iff₀ hr).mpr hRb
  have ht₀ : 0 ≤ R / r := zero_le_one.trans ht₁
  have hdiff : 0 ≤ (R / r) ^ 2 - 1 := by nlinarith only [ht₁, ht₀]
  have hsq : (R / r) ^ 2 - 1 ≤ b ^ 2 - 1 := by gcongr
  have hw' : w.toReal ≤ (C * g * r) ^ 2 :=
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)
      ENNReal.ofReal_ne_top).mpr hw |>.trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))
  calc
    A - A' ≤ ((R / r) ^ 2 - 1) * w.toReal / r ^ 2 := hinc
    _ ≤ (b ^ 2 - 1) * ((C * g * r) ^ 2) / r ^ 2 := by
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hw' hdiff).trans
          (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hr.ne'), mul_one]

/-- Summing the increments band by band retains a bound linear in
the number of bands, as needed in line 5230. -/
public theorem sum_band_increments {a : ℕ → ℝ} {r : ℝ} (n d : ℕ) {B : ℝ}
    (hstep : ∀ l < d, a (n + l + 1) - a (n + l) ≤ B)
    (hr : r - a (n + d) ≤ B) :
    r - a n ≤ (d + 1 : ℝ) * B := by
  have h (e : ℕ) (he : e ≤ d) : a (n + e) - a n ≤ (e : ℝ) * B := by
    induction e with
    | zero => simp
    | succ e ih =>
      have hnext := hstep e (by omega)
      have hprev := ih (by omega)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  linarith only [h d le_rfl, hr]

/-- Normalizing the response by its coefficient cancels the spin term
exactly, as used in the definition of the increment at line 5228. -/
public theorem normalized_response_sub {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (X U V : (ι → ℝ) → ℂ) (x : ι → ℝ)
    (hU : 0 < responseCoeff μ X U) (hV : 0 < responseCoeff μ X V) :
    nonlinearResponse μ X U x / (responseCoeff μ X U : ℂ) -
        nonlinearResponse μ X V x / (responseCoeff μ X V : ℂ) =
      U x / (responseCoeff μ X U : ℂ) - V x / (responseCoeff μ X V : ℂ) := by
  simp only [nonlinearResponse, sub_div]
  rw [mul_comm (responseCoeff μ X U : ℂ), mul_div_cancel_right₀ _ (by exact_mod_cast hU.ne'),
    mul_comm (responseCoeff μ X V : ℂ), mul_div_cancel_right₀ _ (by exact_mod_cast hV.ne')]
  abel

end Phi44.Proofs.TwoGrad
