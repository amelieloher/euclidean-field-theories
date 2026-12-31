module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith

/-!
# Two facts on the laws used in Lemma 12.1

* `oneLink_pointwise_of_top`: a continuous function whose `L^∞` norm for a Gibbs law is at most `B` is bounded by `B` at every field
  (the law has full support), which is how the first bound of Lemma 12.1 holds at every `φ`;
* `oneLink_memLp_exp`: a continuous function of exponential growth lies in `L^n` of a measure with all exponential moments.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {X : Type*} [Fintype X]

public theorem oneLink_pointwise_of_top {W : (X → ℝ) → ℝ} (hW : HasGibbsDensity W) {f : (X → ℝ) → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B) (h : eLpNorm f ⊤ (gibbsLaw W) ≤ ENNReal.ofReal B) (x : X → ℝ) :
    |f x| ≤ B := by
  by_contra hx
  rw [not_le] at hx
  have hU : IsOpen {y | B < |f y|} := isOpen_lt continuous_const hf.abs
  have hpos : 0 < (volume : Measure (X → ℝ)) {y | B < |f y|} := hU.measure_pos _ ⟨x, hx⟩
  have hac : (volume : Measure (X → ℝ)) ≪ gibbsLaw W :=
    absolutelyContinuous_tilted (μ := (volume : Measure (X → ℝ))) (f := fun φ => -W φ) hW.1
  have hae : ∀ᵐ y ∂gibbsLaw W, |f y| ≤ B := by
    filter_upwards [enorm_ae_le_eLpNormEssSup f (gibbsLaw W)] with y hy
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    have hy' : ‖f y‖ₑ ≤ ENNReal.ofReal B := hy.trans h
    rw [← ofReal_norm] at hy'
    simpa using (ENNReal.ofReal_le_ofReal_iff hB).1 hy'
  have hzero : gibbsLaw W {y | B < |f y|} = 0 := by
    have := ae_iff.1 hae
    simpa using this
  exact hpos.ne' (hac hzero)

public theorem oneLink_memLp_exp {μ : Measure (X → ℝ)}
    (hexp : ∀ a : ℝ, Integrable (fun φ : X → ℝ => Real.exp (a * ‖φ‖)) μ) {F : (X → ℝ) → ℝ}
    (hF : Continuous F) {K a : ℝ} (hb : ∀ φ, |F φ| ≤ K * Real.exp (a * ‖φ‖)) (n : ℕ) (hn : 1 ≤ n) :
    MemLp F (n : ℝ≥0∞) μ := by
  refine (integrable_norm_rpow_iff hF.aestronglyMeasurable (by simp; omega) (by simp)).1 ?_
  rw [ENNReal.toReal_natCast]
  have hm : AEStronglyMeasurable (fun x => ‖F x‖ ^ n) μ := (hF.norm.pow n).aestronglyMeasurable
  refine ((hexp (n * a)).const_mul (|K| ^ n)).mono' (by simpa [Real.rpow_natCast] using hm)
    (Filter.Eventually.of_forall fun φ => ?_)
  · rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖F φ‖ ≤ |K| * Real.exp (a * ‖φ‖) := by
      rw [Real.norm_eq_abs]
      exact (hb φ).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _))
    calc ‖F φ‖ ^ n ≤ (|K| * Real.exp (a * ‖φ‖)) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
      _ = |K| ^ n * Real.exp (↑n * a * ‖φ‖) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

end Phi44.Proofs
