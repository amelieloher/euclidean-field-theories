module

public import YMFlow.M3.Proofs.Compositions.Weight
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.PK1

/-!
# l.compositions, helper: smooth series and Taylor remainders

* a series of smooth functions with locally summable bounds on all derivatives is smooth, and differentiates
  termwise (`contDiff_tsum` after multiplying by a bump which is one near the point);
* the linear form `ℓ_u(w) = ½(u₀w₁ - u₁w₀)` and the bounds of the derivatives of `ℓ_u^m`, `m ≤ 2`;
* Leibniz with weights, and the Taylor remainders of order one and two of `D^q g` along a segment.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

/-! ## The linear form `ℓ_u` -/

/-- `ℓ_u(w) = ½(u₀w₁ - u₁w₀)`. -/
def lin (u : Dir → ℝ) : (Dir → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) 1 -
    u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) 0)

theorem lin_apply (u w : Dir → ℝ) : lin u w = (1 / 2 : ℝ) * (u 0 * w 1 - u 1 * w 0) := by
  simp [lin]

theorem abs_lin_le (u w : Dir → ℝ) : |lin u w| ≤ ‖u‖ * ‖w‖ := by
  rw [lin_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |u 0 * w 1| ≤ ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul (Lib.Taylor.abs_coord_le_Compositions u 0) (Lib.Taylor.abs_coord_le_Compositions w 1) (abs_nonneg _) (norm_nonneg _)
  have h2 : |u 1 * w 0| ≤ ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul (Lib.Taylor.abs_coord_le_Compositions u 1) (Lib.Taylor.abs_coord_le_Compositions w 0) (abs_nonneg _) (norm_nonneg _)
  have := abs_sub (u 0 * w 1) (u 1 * w 0)
  linarith

theorem norm_lin_le (u : Dir → ℝ) : ‖lin u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w => by
    rw [Real.norm_eq_abs]
    exact abs_lin_le u w

theorem lin_sub_self (u w : Dir → ℝ) : lin u (w - u) = lin u w := by
  simp only [lin_apply, Pi.sub_apply]
  ring

/-- The derivatives of `ℓ_u`. -/
theorem norm_iteratedFDeriv_lin (u w : Dir → ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun w => lin u w) w‖ ≤ ‖u‖ * Lib.Series.Wt w ^ ((1 : ℝ) - i) := by
  have hW := Lib.Series.one_le_Wt w
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    simp only [Nat.cast_zero, sub_zero, Real.rpow_one]
    refine (abs_lin_le u w).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))
    simp only [Lib.Series.Wt]
    linarith
  · rcases i with _ | i
    · rw [norm_iteratedFDeriv_one]
      have : fderiv ℝ (fun w => lin u w) w = lin u := (lin u).fderiv
      rw [this]
      simp only [zero_add, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      exact norm_lin_le u
    · rw [← norm_iteratedFDeriv_fderiv]
      have : fderiv ℝ (fun w => lin u w) = fun _ => lin u := funext fun w => (lin u).fderiv
      rw [this, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg u) (Lib.Series.Wt_rpow_pos _ w).le

theorem contDiff_lin (u : Dir → ℝ) : ContDiff ℝ ∞ (fun w => lin u w) := (lin u).contDiff

/-- The derivatives of `ℓ_u^m`, `m ≤ 2`. -/
theorem norm_iteratedFDeriv_linPow (u w : Dir → ℝ) (m : ℕ) (hm : m ≤ 2) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun w => lin u w ^ m) w‖ ≤ 2 ^ i * ‖u‖ ^ m * Lib.Series.Wt w ^ ((m : ℝ) - i) := by
  have hW := Lib.Series.one_le_Wt w
  interval_cases m
  · simp only [pow_zero, Nat.cast_zero, zero_sub, mul_one]
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      positivity
  · simp only [pow_one, Nat.cast_one]
    refine (norm_iteratedFDeriv_lin u w i).trans ?_
    have : ‖u‖ * Lib.Series.Wt w ^ ((1 : ℝ) - i) ≤ 2 ^ i * ‖u‖ * Lib.Series.Wt w ^ ((1 : ℝ) - i) := by
      have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have := mul_nonneg (norm_nonneg u) (Lib.Series.Wt_rpow_pos ((1 : ℝ) - i) w).le
      nlinarith
    exact this
  · have h := Lib.Taylor.leibniz_weight (P := fun w => lin u w) (g := fun w => lin u w) (contDiff_lin u) (contDiff_lin u)
      (m := 1) (e := 1) (A := fun _ => ‖u‖) (B := fun _ => ‖u‖) (L := 1) w
      (fun i => norm_iteratedFDeriv_lin u w i) (fun i => by rw [mul_one]; exact norm_iteratedFDeriv_lin u w i) i
    have e : (fun w => lin u w ^ 2) = fun v => lin u v * lin u v := funext fun v => sq _
    rw [e]
    refine h.trans (le_of_eq ?_)
    have hc : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc]
    have : (1 : ℝ) + 1 - i = ((2 : ℕ) : ℝ) - i := by norm_num
    rw [this]
    ring

/-! ## Taylor remainders along a segment -/

end YMFlow.M3.Proofs.Compositions
