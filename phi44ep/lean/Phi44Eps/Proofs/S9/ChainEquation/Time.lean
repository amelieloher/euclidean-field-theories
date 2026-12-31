module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The chain in the time `t = log(R/r)`

Paper `paper/phi44eps.tex`, e.src.sde (line 2975). In the time `t` with `r = R e^{-t}` the matrix `D_{r,R}` has the derivative `S_t = α d_r K_r` (line 201), and the coefficient of the noise
is `σ_t = (α d_r)^{1/2} e^{r²Δ/2}`. On a torus `σ_t` has the inverse `A_t = (α d_r)^{-1/2} e^{-r²Δ/2}`. All these matrices are smooth functions of `t`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.ChainEquation

/-- The change of time `u = R e^{-t}`. -/
theorem integral_changeTime {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc r R)) :
    ∫ u in r..R, f u / u = ∫ t in (0 : ℝ)..Real.log (R / r), f (R * Real.exp (-t)) := by
  have hR := hr.trans_le hrR
  have hl : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hrR)
  have he : R * Real.exp (-Real.log (R / r)) = r := by
    rw [Real.exp_neg, Real.exp_log (div_pos hR hr), inv_div, mul_div_cancel₀ _ hR.ne']
  have him : (fun t : ℝ => R * Real.exp (-t)) '' uIcc 0 (Real.log (R / r)) ⊆ Icc r R := by
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le hl] at ht
    constructor
    · nth_rewrite 1 [← he]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht.2)) hR.le
    · exact mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1))
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.log (R / r)) (f := fun t => R * Real.exp (-t)) (f' := fun t => -(R * Real.exp (-t))) (g := fun u => f u / u)
    (fun t _ => by simpa using ((hasDerivAt_neg t).exp.const_mul R)) (by fun_prop)
    ((hf.mono him).div continuousOn_id fun u hu => (hr.trans_le (him hu).1).ne')
  simp only [neg_zero, Real.exp_zero, mul_one, he] at h
  rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h0 : R * Real.exp (-t) ≠ 0 := (mul_pos hR (Real.exp_pos _)).ne'
  simp only [Function.comp_apply]
  field_simp

variable {N : ℕ} [NeZero N] {ε R : ℝ}

variable (N ε R) in
/-- The inverse `(α d_r)^{-1/2} e^{-r²Δ/2}` of the coefficient of the noise. -/
@[expose] noncomputable def inverseMatrix (t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => (√(alphaExp ε * cutMass ε (R * Real.exp (-t))))⁻¹ * torusHeatKernel N (-((R * Real.exp (-t)) ^ 2 / 2)) (x - y)

variable (N ε R) in
/-- The matrix `S_t = α d_r K_r`. -/
@[expose] noncomputable def rateMatrix (t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => alphaExp ε * cutMass ε (R * Real.exp (-t)) * torusSmoothingKernel N (R * Real.exp (-t)) (x - y)

theorem flow_pos (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (t : ℝ) : 0 < alphaExp ε * cutMass ε (R * Real.exp (-t)) :=
  mul_pos (by unfold alphaExp; linarith) (FreeField.cutMass_pos (by linarith) (mul_pos hR (Real.exp_pos _)))

private theorem heat_mul (s t : ℝ) (x y : TorusSite N) : ∑ z, torusHeatKernel N s (x - z) * torusHeatKernel N t (z - y) = torusHeatKernel N (s + t) (x - y) := by
  rw [← Kernels.torusHeatKernel_mul N s t (x - y), ← Equiv.sum_comp (Equiv.subLeft x)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [show x - z - y = x - y - z by abel]

private theorem heat_zero (x y : TorusSite N) : torusHeatKernel N 0 (x - y) = (1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y := by
  have h : (fun s : ℝ => Real.exp (-0 * s)) = fun _ => 1 := by
    funext s
    simp
  rw [torusHeatKernel, h, LowerKernel.torusLaplaceKernel_one, Matrix.one_apply]
  simp only [sub_eq_zero]

/-- `σ_t A_t = 1`. -/
theorem noise_mul_inverse (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (t : ℝ) : chainNoiseMatrix N ε R t * inverseMatrix N ε R t = 1 := by
  have h0 := (Real.sqrt_pos.2 (flow_pos hε hε1 hR t)).ne'
  ext x y
  rw [Matrix.mul_apply, ← heat_zero, ← add_neg_cancel ((R * Real.exp (-t)) ^ 2 / 2), ← heat_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [chainNoiseMatrix, inverseMatrix]
  field_simp

/-- `A_t S_t = σ_t`. -/
theorem inverse_mul_rate (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (t : ℝ) : inverseMatrix N ε R t * rateMatrix N ε R t = chainNoiseMatrix N ε R t := by
  have h0 := flow_pos hε hε1 hR t
  have h1 := (Real.sqrt_pos.2 h0).ne'
  ext x y
  have h2 : (R * Real.exp (-t)) ^ 2 / 2 = -((R * Real.exp (-t)) ^ 2 / 2) + (R * Real.exp (-t)) ^ 2 := by ring
  rw [Matrix.mul_apply, chainNoiseMatrix, h2, ← heat_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [inverseMatrix, rateMatrix, torusSmoothingKernel]
  nth_rewrite 2 [← Real.mul_self_sqrt h0.le]
  field_simp

private theorem contDiff_heat (x : TorusSite N) : ContDiff ℝ 1 fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

private theorem contDiff_flow (hR : 0 < R) : ContDiff ℝ 1 fun t : ℝ => alphaExp ε * cutMass ε (R * Real.exp (-t)) := by
  unfold cutMass
  have h : ContDiff ℝ 1 fun t : ℝ => (R * Real.exp (-t)) ^ (-alphaExp ε) := ContDiff.rpow_const_of_ne (by fun_prop) fun t => (mul_pos hR (Real.exp_pos _)).ne'
  exact contDiff_const.mul (h.div_const _)

private theorem contDiff_sqrt (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) : ContDiff ℝ 1 fun t : ℝ => √(alphaExp ε * cutMass ε (R * Real.exp (-t))) :=
  (contDiff_flow hR).sqrt fun t => (flow_pos hε hε1 hR t).ne'

theorem contDiff_noise (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (x y : TorusSite N) : ContDiff ℝ 1 fun t => chainNoiseMatrix N ε R t x y :=
  (contDiff_sqrt hε hε1 hR).mul ((contDiff_heat (x - y)).comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => (R * Real.exp (-t)) ^ 2 / 2))

theorem contDiff_inverse (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (x y : TorusSite N) : ContDiff ℝ 1 fun t => inverseMatrix N ε R t x y :=
  ((contDiff_sqrt hε hε1 hR).inv fun t => (Real.sqrt_pos.2 (flow_pos hε hε1 hR t)).ne').mul
    ((contDiff_heat (x - y)).comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => -((R * Real.exp (-t)) ^ 2 / 2)))

theorem continuous_rate (hR : 0 < R) (x y : TorusSite N) : Continuous fun t => rateMatrix N ε R t x y :=
  (contDiff_flow hR).continuous.mul ((contDiff_heat (x - y)).continuous.comp (by fun_prop : Continuous fun t : ℝ => (R * Real.exp (-t)) ^ 2))

/-- `D_{r,R} = ∫₀ᵗ S_u du` for `r = R e^{-t}` (line 201). -/
theorem window_eq_integral (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hR : 0 < R) (t : ℝ) (x y : TorusSite N) :
    torusWindowMatrix N ε (R * Real.exp (-t)) (ENNReal.ofReal R) x y = ∫ s in (0 : ℝ)..t, rateMatrix N ε R s x y := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => R * Real.exp (-t)) (-(R * Real.exp (-t))) t := by simpa using ((hasDerivAt_neg t).exp.const_mul R)
  refine eq_of_hasDerivAt (f := fun t => torusWindowMatrix N ε (R * Real.exp (-t)) (ENNReal.ofReal R) x y) (f' := fun t => rateMatrix N ε R t x y) (fun t => ?_)
    (fun t => hasDerivAt_primitive (continuous_rate hR x y) 0 t) ?_ t
  · have h0 := (mul_pos hR (Real.exp_pos (-t))).ne'
    simp only [torusWindowMatrix, torusWindowKernel_ofReal N ε _ hR]
    refine ((HasDerivAt.comp t (Partition.hasDerivAt_torusCutKernel N hε (by linarith) (mul_pos hR (Real.exp_pos (-t))) (x - y)) (h1 t)).sub_const _).congr_deriv ?_
    rw [rateMatrix]
    field_simp
  · simp [torusWindowMatrix, torusWindowKernel_ofReal N ε _ hR]

end Phi44Eps.Proofs.ChainEquation
