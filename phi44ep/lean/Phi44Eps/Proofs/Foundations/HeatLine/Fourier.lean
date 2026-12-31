module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel of `ℤ` as a Fourier coefficient and as a double series

* `lineSymbol t z = e^{-2t(1-cos z)}`, an entire function; `lineHeatKernel_complex`: `p_t(n)` is its Fourier coefficient.
* `pairWeight t (k,l) = e^{-2t} t^{k+l}/(k! l!)`; `hasSum_pairWeight_exp`: `lineSymbol t θ = ∑ pairWeight t (k,l) e^{i(k-l)θ}`.
* `hasSum_lineHeatKernel`: `p_t(n)` is the sum of the weights with `k - l = n`, for all real `t`.
* `hasSum_lineHeatKernel_exp`: `∑ₙ p_t(n) e^{inθ} = lineSymbol t θ`.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs.HeatLine

/-- The symbol `e^{-2t(1-cos z)}` of the heat semigroup of `ℤ`, for complex `z`. -/
@[expose] noncomputable def lineSymbol (t : ℝ) (z : ℂ) : ℂ := cexp (-(2 * (t : ℂ) * (1 - Complex.cos z)))

theorem lineSymbol_ofReal (t θ : ℝ) : lineSymbol t θ = (Real.exp (-(2 * t * (1 - Real.cos θ))) : ℝ) := by
  unfold lineSymbol; push_cast; rfl

theorem differentiable_lineSymbol (t : ℝ) : Differentiable ℂ (lineSymbol t) := by
  unfold lineSymbol; fun_prop

theorem continuous_lineSymbol (t : ℝ) : Continuous fun θ : ℝ => lineSymbol t θ :=
  (differentiable_lineSymbol t).continuous.comp Complex.continuous_ofReal

private theorem integral_sin_symbol (t : ℝ) (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ => Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ))
  simp only [Real.cos_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- `p_t(n) = (2π)⁻¹ ∫ e^{inθ} e^{-2t(1-cos θ)} dθ`: the odd part vanishes. -/
theorem lineHeatKernel_complex (t : ℝ) (n : ℤ) :
    ((lineHeatKernel t n : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, cexp (I * n * (θ : ℂ)) * lineSymbol t θ := by
  have hpt (θ : ℝ) : cexp (I * n * (θ : ℂ)) * lineSymbol t θ =
      ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ) : ℝ) : ℂ) +
        I * ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) : ℝ) : ℂ) := by
    rw [lineSymbol_ofReal, show I * n * (θ : ℂ) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  have i1 : IntervalIntegrable (fun θ : ℝ => ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_sin_symbol, lineHeatKernel]
  push_cast; ring

theorem lineHeatKernel_neg (t : ℝ) (n : ℤ) : lineHeatKernel t (-n) = lineHeatKernel t n := by
  unfold lineHeatKernel; simp

/-- The weight `e^{-2t} t^{k+l}/(k! l!)` of `k` steps to the right and `l` steps to the left. -/
@[expose] noncomputable def pairWeight (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * t)) * (t ^ (p.1 + p.2) / (p.1.factorial * p.2.factorial))

theorem pairWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (p : ℕ × ℕ) : 0 ≤ pairWeight t p := by
  unfold pairWeight; positivity

theorem summable_abs_pairWeight (t : ℝ) : Summable fun p => |pairWeight t p| := by
  have h := (Real.summable_pow_div_factorial |t|).mul_of_nonneg (Real.summable_pow_div_factorial |t|)
    (fun _ => by positivity) (fun _ => by positivity)
  refine (h.mul_left (Real.exp (-(2 * t)))).congr fun p => ?_
  simp only [pairWeight, abs_mul, abs_div, abs_pow, Real.abs_exp, Nat.abs_cast, pow_add]
  field_simp

private theorem hasSum_exp_series (z : ℂ) : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (cexp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

/-- `e^{-2t(1-cos θ)} = ∑_{k,l} pairWeight t (k,l) e^{i(k-l)θ}`. -/
theorem hasSum_pairWeight_exp (t θ : ℝ) :
    HasSum (fun p : ℕ × ℕ => (pairWeight t p : ℂ) * cexp (I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * θ)) (lineSymbol t θ) := by
  have h1 := hasSum_exp_series (t * cexp (I * θ))
  have h2 := hasSum_exp_series (t * cexp (-(I * θ)))
  have h := ((h1.mul h2 (summable_mul_of_summable_norm h1.summable.norm h2.summable.norm)).mul_left
    (cexp (-(2 * (t : ℂ)))))
  convert h using 1
  · funext p
    have e : cexp (I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * θ) = cexp (I * θ) ^ p.1 * cexp (-(I * θ)) ^ p.2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]
    simp only [pairWeight, mul_pow, pow_add]
    push_cast
    ring
  · rw [lineSymbol, ← Complex.exp_add, ← Complex.exp_add, Complex.cos]
    congr 1
    rw [show (θ : ℂ) * I = I * θ by ring, show -(θ : ℂ) * I = -(I * θ) by ring]
    ring

theorem integral_exp_int (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, cexp (I * m * (θ : ℂ)) = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hm)
    rw [integral_exp_mul_complex hc]
    have : cexp (I * m * (Real.pi : ℂ)) = cexp (I * m * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show I * m * (Real.pi : ℂ) = I * m * ((-Real.pi : ℝ) : ℂ) + m * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

/-- `p_t(n) = ∑_{k-l=n} e^{-2t} t^{k+l}/(k! l!)`, for all real `t`. -/
theorem hasSum_lineHeatKernel (t : ℝ) (n : ℤ) :
    HasSum (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = n} => pairWeight t p.1) (lineHeatKernel t n) := by
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun (p : ℕ × ℕ) (θ : ℝ) => cexp (I * ((-n : ℤ) : ℂ) * θ) *
      ((pairWeight t p : ℂ) * cexp (I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * θ)))
    (f := fun θ : ℝ => cexp (I * ((-n : ℤ) : ℂ) * θ) * lineSymbol t θ)
    (fun p _ => |pairWeight t p|)
    (fun p => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall fun θ _ => by
      have e (m : ℤ) : ‖cexp (I * (m : ℂ) * θ)‖ = 1 := by
        rw [show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, e, e, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one])
    (Filter.Eventually.of_forall fun _ _ => summable_abs_pairWeight t)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (hasSum_pairWeight_exp t θ).mul_left _)
  have h := hmain.mul_left (2 * (Real.pi : ℂ))⁻¹
  rw [← lineHeatKernel_complex, lineHeatKernel_neg] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have e (p : ℕ × ℕ) : (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, cexp (I * ((-n : ℤ) : ℂ) * θ) *
      ((pairWeight t p : ℂ) * cexp (I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * θ)) =
      ((Set.indicator {p : ℕ × ℕ | (p.1 : ℤ) - p.2 = n} (pairWeight t) p : ℝ) : ℂ) := by
    have e1 (θ : ℝ) : cexp (I * ((-n : ℤ) : ℂ) * θ) * ((pairWeight t p : ℂ) * cexp (I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * θ)) =
        (pairWeight t p : ℂ) * cexp (I * (((p.1 : ℤ) - p.2 - n : ℤ) : ℂ) * θ) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hp : (p.1 : ℤ) - p.2 = n
    · rw [ite_eq_left (by omega), Set.indicator_of_mem (by exact hp)]; field_simp
    · rw [ite_eq_right (by omega), Set.indicator_of_notMem (by exact hp)]; simp
  simp_rw [e] at h
  have h' : HasSum (Set.indicator {p : ℕ × ℕ | (p.1 : ℤ) - p.2 = n} (pairWeight t)) (lineHeatKernel t n) :=
    Complex.hasSum_ofReal.mp h
  exact (hasSum_subtype_iff_indicator (f := pairWeight t) (s := {p : ℕ × ℕ | (p.1 : ℤ) - p.2 = n})).mpr h'

/-- The Fourier series `∑ₙ p_t(n) e^{inθ} = e^{-2t(1-cos θ)}`. -/
theorem hasSum_lineHeatKernel_exp (t θ : ℝ) :
    HasSum (fun n : ℤ => (lineHeatKernel t n : ℂ) * cexp (I * n * θ)) (lineSymbol t θ) := by
  have h := (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => (p.1 : ℤ) - p.2).hasSum_iff.mpr (hasSum_pairWeight_exp t θ)
  refine h.sigma fun n => ?_
  have h' := (Complex.hasSum_ofReal.mpr (hasSum_lineHeatKernel t n)).mul_right (cexp (I * n * θ))
  convert h' using 1
  funext p
  obtain ⟨p, rfl⟩ := p
  rfl

end Phi44Eps.Proofs.HeatLine
