module

public import Phi44.Statements.S12.SecondDerivativeLocality
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-!
# Combining the locality bounds across scales

The squared-norm form of the induction at paper lines 4246–4250.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem enorm_add_sq_le (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at he
  simpa only [ENNReal.ofReal_ofNat] using he

/-- Squared tail bound for a sum, with integrability supplied by the
square-integrable weak Hessian entries. -/
public theorem farNormSq_add_le {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {U V : TorusField N → TorusSite N → TorusSite N → ℂ}
    (hU : ∀ x y, MemLp (fun φ => U φ x y) 2 μ)
    (hV : ∀ x y, MemLp (fun φ => V φ x y) 2 μ) (d : ℝ) :
    farNormSq μ (fun φ x y => U φ x y + V φ x y) d ≤
      2 * (farNormSq μ U d + farNormSq μ V d) := by
  classical
  unfold farNormSq
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · have hf : AEMeasurable (fun φ => ‖U φ x y‖ₑ ^ 2) μ :=
      (hU x y).aestronglyMeasurable.aemeasurable.enorm.pow_const 2
    have hg : AEMeasurable (fun φ => ‖V φ x y‖ₑ ^ 2) μ :=
      (hV x y).aestronglyMeasurable.aemeasurable.enorm.pow_const 2
    calc
      _ ≤ ∫⁻ φ, 2 * (‖U φ x y‖ₑ ^ 2 + ‖V φ x y‖ₑ ^ 2) ∂μ :=
        lintegral_mono fun φ => enorm_add_sq_le (U φ x y) (V φ x y)
      _ = _ := by
        have hfg : AEMeasurable (fun φ => ‖U φ x y‖ₑ ^ 2 + ‖V φ x y‖ₑ ^ 2) μ := hf.add hg
        rw [lintegral_const_mul'' _ hfg, lintegral_add_left' (f := fun φ => ‖U φ x y‖ₑ ^ 2) hf]
  · simp only [add_zero, mul_zero, le_refl]

/-- If the previous tail contributes at most half of the new scale's
allowance, the normalized squared tails stay bounded. -/
public theorem squared_tail_induction (m : ℕ) (s d : ℕ → ℝ≥0∞) (B q : ℝ≥0∞)
    (h0 : s 0 ≤ B * d 0)
    (hstep : ∀ j < m, s (j + 1) ≤ B * d (j + 1) + q * s j)
    (habsorb : ∀ j < m, q * (2 * B * d j) ≤ B * d (j + 1)) :
    ∀ j ≤ m, s j ≤ 2 * B * d j := by
  intro j hj
  induction j with
  | zero =>
    exact h0.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left' (by norm_num))
  | succ j ih =>
    have hjm : j < m := hj
    calc
      _ ≤ B * d (j + 1) + q * s j := hstep j hjm
      _ ≤ B * d (j + 1) + q * (2 * B * d j) := by gcongr; exact ih hjm.le
      _ ≤ B * d (j + 1) + B * d (j + 1) := add_le_add_right (habsorb j hjm) _
      _ = _ := by rw [← two_mul, mul_assoc]

end Phi44.Proofs.Average
