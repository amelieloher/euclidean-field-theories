module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second moment from two-sided exponential moments

Used for Lemma 5.9(i) of `paper/phi44eps.tex`, line 1078: compare the terms of order `t²` in `E[e^{tF}] ≤ e^{t²C/2}`. No mean has to be subtracted: `1 + x²/2 ≤ cosh x` bounds `E[F²]` itself.

Ported from the formalization of the four-dimensional model, `Phi44/Proofs/S9/Infrared/Moments.lean`.
-/

public section

open MeasureTheory Filter Set Topology

namespace Phi44Eps.Proofs.Infrared

private theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq_tsum]
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg (Even.pow_nonneg ⟨n, two_mul n⟩ _) (by positivity) : ∀ n ∉ Finset.range 2, 0 ≤ x ^ (2 * n) / ↑(Nat.factorial (2 * n)))
  simpa [Finset.sum_range_succ] using h

/-- If `E[e^{tF}] ≤ e^{t²C/2}` for all real `t`, then `E[F²] ≤ C`. -/
theorem secondMoment_le_of_expIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (F : X → ℝ) (hF : Measurable F) (C : ℝ)
    (h : ∀ t : ℝ, Integrable (fun x => Real.exp (t * F x)) μ ∧ (∫ x, Real.exp (t * F x) ∂μ) ≤ Real.exp (t ^ 2 / 2 * C)) :
    Integrable (fun x => F x ^ 2) μ ∧ ∫ x, F x ^ 2 ∂μ ≤ C := by
  have hcosh (t : ℝ) : Integrable (fun x => Real.cosh (t * F x)) μ ∧ (∫ x, Real.cosh (t * F x) ∂μ) ≤ Real.exp (t ^ 2 / 2 * C) := by
    simp only [Real.cosh_eq, ← neg_mul]
    refine ⟨((h t).1.add (h (-t)).1).div_const 2, ?_⟩
    rw [integral_div, integral_add (h t).1 (h (-t)).1]
    have hm := (h (-t)).2
    rw [neg_sq] at hm
    linarith only [(h t).2, hm]
  have hsq : Integrable (fun x => F x ^ 2) μ := by
    refine ((hcosh 1).1.const_mul 2).mono' (hF.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    linarith only [one_add_sq_div_two_le_cosh (F x)]
  refine ⟨hsq, ?_⟩
  have hb (s : ℝ) (hs : 0 < s) : (∫ x, F x ^ 2 ∂μ) ≤ (Real.exp (s * C) - 1) / s := by
    let t := √(2 * s)
    have ht : t ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
    have hpoint (x : X) : 1 + s * F x ^ 2 ≤ Real.cosh (t * F x) := by
      have hp := one_add_sq_div_two_le_cosh (t * F x)
      rw [mul_pow, ht] at hp
      convert hp using 1
      ring
    have hmono := integral_mono ((integrable_const (1 : ℝ)).add (hsq.const_mul s)) (hcosh t).1 hpoint
    simp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) (hsq.const_mul s), integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at hmono
    have hbound := (hcosh t).2
    rw [ht, show 2 * s / 2 = s by ring] at hbound
    apply (le_div_iff₀ hs).2
    linarith only [hmono, hbound]
  have hd : HasDerivAt (fun s : ℝ => Real.exp (s * C)) C 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 * C)).comp 0 ((hasDerivAt_id 0).mul_const C)
  have hlim : Tendsto (fun s => (Real.exp (s * C) - 1) / s) (𝓝[>] 0) (𝓝 C) := by
    simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => hb s hs)

end Phi44Eps.Proofs.Infrared
