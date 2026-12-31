module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
public import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel of `ℤ`: elementary properties

The target is `lineHeatKernelBasic`. Positivity and the total mass come from the double series and the Fourier series of `HeatLine.Fourier`, the heat equation from
differentiation under the integral, the semigroup from the product of the Fourier series.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs

namespace HeatLine

/-- One term of the double series is a lower bound. -/
theorem pairWeight_le_lineHeatKernel {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    pairWeight t (n.toNat, (-n).toNat) ≤ lineHeatKernel t n :=
  le_hasSum (hasSum_lineHeatKernel t n) ⟨(n.toNat, (-n).toNat), by simp only []; omega⟩ fun p _ => pairWeight_nonneg ht p.1

theorem lineHeatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : 0 ≤ lineHeatKernel t n :=
  (pairWeight_nonneg ht _).trans (pairWeight_le_lineHeatKernel ht n)

theorem lineHeatKernel_pos {t : ℝ} (ht : 0 < t) (n : ℤ) : 0 < lineHeatKernel t n := by
  refine lt_of_lt_of_le ?_ (pairWeight_le_lineHeatKernel ht.le n)
  unfold pairWeight; positivity

theorem hasSum_lineHeatKernel_one (t : ℝ) : HasSum (lineHeatKernel t) 1 := by
  have h := hasSum_lineHeatKernel_exp t 0
  have h0 : lineSymbol t ((0 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simp [lineSymbol]
  rw [h0] at h
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  exact Complex.hasSum_ofReal.mp h

theorem lineHeatKernel_zero (n : ℤ) : lineHeatKernel 0 n = if n = 0 then 1 else 0 := by
  have h := lineHeatKernel_complex 0 n
  have h1 (z : ℂ) : lineSymbol 0 z = 1 := by simp [lineSymbol]
  simp_rw [h1, mul_one] at h
  rw [integral_exp_int] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  split_ifs at h ⊢
  · rw [inv_mul_cancel₀ hpi] at h; exact_mod_cast h
  · rw [mul_zero] at h; exact_mod_cast h

private theorem symbol_le {s t θ : ℝ} (hs : |s| ≤ |t| + 1) :
    Real.exp (-(2 * s * (1 - Real.cos θ))) ≤ Real.exp (4 * (|t| + 1)) := by
  apply Real.exp_le_exp.mpr
  have h1 := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos θ
  have h3 := neg_abs_le s
  nlinarith [abs_nonneg s, mul_nonneg (abs_nonneg s) (by linarith : 0 ≤ 1 + Real.cos θ),
    mul_nonneg (by linarith : 0 ≤ |s| + s) (by linarith : 0 ≤ 1 - Real.cos θ)]

/-- The heat equation. -/
theorem hasDerivAt_lineHeatKernel (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => lineHeatKernel s n)
      (lineHeatKernel t (n + 1) + lineHeatKernel t (n - 1) - 2 * lineHeatKernel t n) t := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -Real.pi) (b := Real.pi) (x₀ := t) (s := Metric.ball t 1)
    (F := fun (s θ : ℝ) => Real.exp (-(2 * s * (1 - Real.cos θ))) * Real.cos (n * θ))
    (F' := fun (s θ : ℝ) => Real.exp (-(2 * s * (1 - Real.cos θ))) * (-(2 * (1 - Real.cos θ))) * Real.cos (n * θ))
    (bound := fun _ => Real.exp (4 * (|t| + 1)) * 4 * 1)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ s hs => by
      have hs' : |s| ≤ |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        linarith [abs_sub_abs_le_abs_sub s t]
      have h2 : |-(2 * (1 - Real.cos θ))| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul (mul_le_mul (symbol_le hs') h2 (abs_nonneg _) (Real.exp_pos _).le) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ s _ => by
      have h : HasDerivAt (fun s : ℝ => -(2 * s * (1 - Real.cos θ))) (-(2 * (1 - Real.cos θ))) s := by
        have h := (((hasDerivAt_id s).const_mul 2).mul_const (1 - Real.cos θ)).neg
        simp only [mul_one] at h
        exact h
      exact h.exp.mul_const _)
  refine (key.2.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
  have hc (m : ℤ) : IntervalIntegrable (fun θ : ℝ => Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (m * θ))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hpt (θ : ℝ) : Real.exp (-(2 * t * (1 - Real.cos θ))) * (-(2 * (1 - Real.cos θ))) * Real.cos (n * θ) =
      Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos ((n + 1 : ℤ) * θ) +
        Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos ((n - 1 : ℤ) * θ) -
        2 * (Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ)) := by
    push_cast
    rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub ((hc (n + 1)).add (hc (n - 1))) ((hc n).const_mul 2),
    intervalIntegral.integral_add (hc (n + 1)) (hc (n - 1)), intervalIntegral.integral_const_mul]
  unfold lineHeatKernel
  ring

theorem lineSymbol_add (s t : ℝ) (z : ℂ) : lineSymbol s z * lineSymbol t z = lineSymbol (s + t) z := by
  unfold lineSymbol; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The semigroup property. -/
theorem hasSum_lineHeatKernel_mul {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (n : ℤ) :
    HasSum (fun m => lineHeatKernel s m * lineHeatKernel t (n - m)) (lineHeatKernel (s + t) n) := by
  have hnorm (θ : ℝ) : ‖lineSymbol t θ‖ ≤ Real.exp (4 * (|t| + 1)) := by
    rw [lineSymbol_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact symbol_le (by linarith)
  have he (m : ℤ) (θ : ℝ) : ‖cexp (I * (m : ℂ) * θ)‖ = 1 := by
    rw [show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  -- the Fourier series of the first factor, at `-θ`
  have hser (θ : ℝ) : HasSum (fun m : ℤ => (lineHeatKernel s m : ℂ) * (cexp (I * ((n - m : ℤ) : ℂ) * θ) * lineSymbol t θ))
      (cexp (I * n * θ) * lineSymbol (s + t) θ) := by
    have h := (hasSum_lineHeatKernel_exp s (-θ)).mul_left (cexp (I * n * θ) * lineSymbol t θ)
    have h0 : lineSymbol s ((-θ : ℝ) : ℂ) = lineSymbol s θ := by simp [lineSymbol]
    rw [h0] at h
    convert h using 1
    · funext m
      have : cexp (I * ((n - m : ℤ) : ℂ) * θ) = cexp (I * n * θ) * cexp (I * m * ((-θ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    · rw [← lineSymbol_add]; ring
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun (m : ℤ) (θ : ℝ) => (lineHeatKernel s m : ℂ) * (cexp (I * ((n - m : ℤ) : ℂ) * θ) * lineSymbol t θ))
    (f := fun θ : ℝ => cexp (I * n * θ) * lineSymbol (s + t) θ)
    (fun m _ => lineHeatKernel s m * Real.exp (4 * (|t| + 1)))
    (fun m => (continuous_const.mul ((by fun_prop : Continuous fun θ : ℝ => cexp (I * ((n - m : ℤ) : ℂ) * θ)).mul
      (continuous_lineSymbol t))).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun θ _ => by
      rw [norm_mul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lineHeatKernel_nonneg hs m)]
      exact mul_le_mul_of_nonneg_left (hnorm θ) (lineHeatKernel_nonneg hs m))
    (Filter.Eventually.of_forall fun _ _ => (hasSum_lineHeatKernel_one s).summable.mul_right _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hser θ)
  have h := hmain.mul_left (2 * (Real.pi : ℂ))⁻¹
  rw [← lineHeatKernel_complex] at h
  refine Complex.hasSum_ofReal.mp ?_
  convert h using 1
  funext m
  rw [intervalIntegral.integral_const_mul, mul_left_comm, ← lineHeatKernel_complex]
  push_cast; rfl

end HeatLine

open HeatLine in
/-- **The heat kernel of `ℤ`, elementary properties** (row K1). -/
theorem lineHeatKernelBasic : Phi44Eps.LineHeatKernel.partBasic.Stmt :=
  ⟨fun t ht => ⟨lineHeatKernel_nonneg ht, hasSum_lineHeatKernel_one t, fun h => lineHeatKernel_pos h⟩,
    fun t n => ⟨lineHeatKernel_neg t n, lineHeatKernel_zero n, hasDerivAt_lineHeatKernel t n, hasSum_lineHeatKernel t n⟩,
    fun _ t hs _ n => hasSum_lineHeatKernel_mul hs t n⟩

end Phi44Eps.Proofs
