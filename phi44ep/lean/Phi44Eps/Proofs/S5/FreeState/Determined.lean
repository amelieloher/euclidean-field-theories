module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exponential moments from the moments

Paper `paper/phi44eps.tex`, lines 983 and 5699 ("these moments determine the law"). If a law has the moments of a law with exponential moments, it has exponential
moments too: by monotone convergence `E[cosh(tφ(x))] = ∑ₙ t²ⁿ E[φ(x)²ⁿ]/(2n)!` for both laws. So the law is determined among all laws, not only among those with
exponential moments.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FreeState

/-- `E[cosh(tφ(x))]` as a series in the moments, in `[0,∞]`. -/
private theorem lintegral_cosh {ν : Measure Field} (x : Site) (hν : ∀ n : ℕ, Integrable (fun φ : Field => φ x ^ n) ν) (t : ℝ) :
    ∫⁻ φ, ENNReal.ofReal (Real.cosh (t * φ x)) ∂ν = ∑' n : ℕ, ENNReal.ofReal (t ^ (2 * n) / (2 * n).factorial * ∫ φ, φ x ^ (2 * n) ∂ν) := by
  have hnn (n : ℕ) (φ : Field) : 0 ≤ t ^ (2 * n) / (2 * n).factorial * φ x ^ (2 * n) :=
    mul_nonneg (div_nonneg ((even_two_mul n).pow_nonneg t) (Nat.cast_nonneg _)) ((even_two_mul n).pow_nonneg _)
  have h1 (φ : Field) : ENNReal.ofReal (Real.cosh (t * φ x)) = ∑' n : ℕ, ENNReal.ofReal (t ^ (2 * n) / (2 * n).factorial * φ x ^ (2 * n)) := by
    have h2 := Real.hasSum_cosh (t * φ x)
    have h3 : (fun n : ℕ => (t * φ x) ^ (2 * n) / ((2 * n).factorial : ℝ)) = fun n => t ^ (2 * n) / (2 * n).factorial * φ x ^ (2 * n) := by
      funext n
      rw [mul_pow]
      ring
    rw [h3] at h2
    rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n φ) h2.summable]
  simp only [h1]
  rw [lintegral_tsum fun n => (by fun_prop : Measurable fun φ : Field => ENNReal.ofReal (t ^ (2 * n) / (2 * n).factorial * φ x ^ (2 * n))).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hν (2 * n)).const_mul _) (ae_of_all _ (hnn n))]

/-- A law with the moments of a law with exponential moments has exponential moments. -/
theorem hasExpMoments_of_spinMoment_eq {μ ν : Measure Field} (hμ : HasExpMoments μ) (hν : IsProbabilityMeasure ν)
    (h : ∀ (m : ℕ) (x : Fin m → Site), Integrable (fun φ : Field => ∏ i, φ (x i)) ν ∧ spinMoment ν univ x = spinMoment μ univ x) :
    HasExpMoments ν := by
  have hP := hμ.1
  have i1 (x : Site) (n : ℕ) : Integrable (fun φ : Field => φ x ^ n) ν := by simpa using (h n fun _ => x).1
  have e1 (x : Site) (n : ℕ) : ∫ φ, φ x ^ n ∂ν = ∫ φ, φ x ^ n ∂μ := by simpa [spinMoment] using (h n fun _ => x).2
  have habs (x : Site) (t : ℝ) (φ : Field) : Real.exp (t * φ x) ≤ Real.exp (|t| * ∑ y ∈ {x}, |φ y|) := by
    rw [sum_singleton, ← abs_mul]
    exact Real.exp_le_exp.2 (le_abs_self _)
  have i2 (x : Site) (t : ℝ) : Integrable (fun φ : Field => Real.exp (t * φ x)) μ :=
    (hμ.2 {x} |t|).mono' (by fun_prop : Measurable fun φ : Field => Real.exp (t * φ x)).aestronglyMeasurable
      (ae_of_all _ fun φ => by rw [Real.norm_eq_abs, Real.abs_exp]; exact habs x t φ)
  have i3 (x : Site) (n : ℕ) : Integrable (fun φ : Field => φ x ^ n) μ := by
    refine ((hμ.2 {x} 1).const_mul (n.factorial : ℝ)).mono' (by fun_prop : Measurable fun φ : Field => φ x ^ n).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_pow, sum_singleton, one_mul]
    have := Real.pow_div_factorial_le_exp _ (abs_nonneg (φ x)) n
    rwa [div_le_iff₀' (by positivity)] at this
  have i4 (x : Site) (t : ℝ) : Integrable (fun φ : Field => Real.cosh (t * φ x)) ν := by
    have hm : Measurable fun φ : Field => Real.cosh (t * φ x) := Real.continuous_cosh.measurable.comp (by fun_prop)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun φ => (Real.cosh_pos _).le), lintegral_cosh x (i1 x) t]
    simp only [e1]
    rw [← lintegral_cosh x (i3 x) t, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun φ => (Real.cosh_pos _).le)]
    have h1 := ((i2 x t).add (i2 x (-t))).div_const 2
    refine (h1.congr (ae_of_all _ fun φ => ?_)).2
    simp only [Pi.add_apply, Real.cosh_eq, neg_mul]
  refine ⟨hν, fun s C => ?_⟩
  have hsum : Integrable (fun φ : Field => 1 + ∑ x ∈ s, 2 * Real.cosh (|C| * #s * φ x)) ν :=
    (integrable_const 1).add (integrable_finsetSum _ fun x _ => (i4 x _).const_mul 2)
  refine hsum.mono' (by fun_prop : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine (exp_sum_abs_le s C φ).trans_eq ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Real.cosh_eq, neg_mul]
  ring

end Phi44Eps.Proofs.FreeState
