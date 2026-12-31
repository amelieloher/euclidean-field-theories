module

public import YMFlow.M2.Proofs.GaussAverage.Core
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# l.gaussaverage, helper: the final arithmetic (09:38)

With `ℓ = log β ≥ 1`, `B = 1 + ℓ`, `W = 2(C₀ + u + 2)` and `R = ⌈W(1+ℓ²)ℓ/c₀⌉`: the factor of the near tuples
is a power of `B`, `E(R) ≤ C₀β^{C₀-W}`, the far tuples give `B^q β^{C₀ - W/2}`, the bad event `B^6 β^{-W/2}`,
and `B^q ≤ (1 + 2q/ε)^q β^{ε/2}`. `log 3 > 1` is copied from M2 `Proofs/Localisation/PartI.lean`,
`exp_neg_sq_le` and `inv_one_sub_exp_le` from M2 `Proofs/Localisation/{Gauss,Sums}.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Elementary facts -/

/-- **Polylogarithms**: `(1 + log β)^q ≤ (1 + q/δ)^q β^δ`. -/
theorem polylog_le {β q δ : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) (hδ : 0 < δ) :
    (1 + Real.log β) ^ q ≤ (1 + q / δ) ^ q * β ^ δ := by
  have hβ0 : 0 < β := by linarith
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  rcases hq.eq_or_lt with h0 | hq0
  · subst h0; simp only [Real.rpow_zero, zero_div, add_zero, one_mul]; exact Real.one_le_rpow hβ hδ.le
  set δ' := δ / q
  have hδ' : 0 < δ' := by positivity
  have h1 := Real.log_le_rpow_div hβ0.le hδ'
  have h2 : 1 ≤ β ^ δ' := Real.one_le_rpow hβ hδ'.le
  have h3 : 1 + Real.log β ≤ (1 + q / δ) * β ^ δ' := by
    have : q / δ = 1 / δ' := by simp only [δ']; field_simp
    rw [this, add_mul, one_mul]
    have : β ^ δ' / δ' = 1 / δ' * β ^ δ' := by ring
    linarith
  calc (1 + Real.log β) ^ q ≤ ((1 + q / δ) * β ^ δ') ^ q := Real.rpow_le_rpow (by linarith) h3 hq
    _ = (1 + q / δ) ^ q * β ^ δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hβ0.le]
        congr 2
        simp only [δ']; field_simp

/-! ## The choices -/

/-- `W = 2(C₀ + u + 2)`. -/
@[expose] def Wc (C₀ u : ℝ) : ℝ := 2 * (C₀ + u + 2)

/-- The radius `R = ⌈W (1 + ℓ²) ℓ / c₀⌉`. -/
@[expose] def Rr (c₀ C₀ u β : ℝ) : ℕ := ⌈Wc C₀ u * (1 + Real.log β ^ 2) * Real.log β / c₀⌉₊

section Bounds

variable {c₀ C₀ u β : ℝ}

theorem W_pos (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) : 0 < Wc C₀ u := by unfold Wc; linarith

private theorem Rr_ge : Wc C₀ u * (1 + Real.log β ^ 2) * Real.log β / c₀ ≤ Rr c₀ C₀ u β :=
  Nat.le_ceil _

/-- `2R + 1 ≤ (2W/c₀ + 3) B³`. -/
theorem two_R_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hβ : 3 ≤ β) :
    2 * (Rr c₀ C₀ u β : ℝ) + 1 ≤ (2 * Wc C₀ u / c₀ + 3) * (1 + Real.log β) ^ 3 := by
  have hW := W_pos hC₀ hu
  have hl := Lib.Gaussian.one_le_log hβ
  have h0 : 0 ≤ Wc C₀ u * (1 + Real.log β ^ 2) * Real.log β / c₀ := by positivity
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : (1 + Real.log β ^ 2) * Real.log β ≤ (1 + Real.log β) ^ 3 := by nlinarith
  have h3 : (1 : ℝ) ≤ (1 + Real.log β) ^ 3 := one_le_pow₀ (by linarith)
  have h4 : Wc C₀ u * (1 + Real.log β ^ 2) * Real.log β / c₀ ≤ Wc C₀ u / c₀ * (1 + Real.log β) ^ 3 := by
    rw [mul_assoc, mul_div_right_comm, mul_comm (Wc C₀ u / c₀)]
    rw [mul_comm ((1 + Real.log β ^ 2) * Real.log β)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : (2 * Wc C₀ u / c₀ + 3) * (1 + Real.log β) ^ 3 =
      2 * (Wc C₀ u / c₀ * (1 + Real.log β) ^ 3) + 3 * (1 + Real.log β) ^ 3 := by ring
  unfold Rr
  rw [h5]
  linarith

private theorem W_log_le (hc₀ : 0 < c₀) :
    Wc C₀ u * Real.log β ≤ c₀ * (Rr c₀ C₀ u β : ℝ) / (1 + Real.log β ^ 2) := by
  have hL : 0 < 1 + Real.log β ^ 2 := by positivity
  have h1 := Rr_ge (c₀ := c₀) (C₀ := C₀) (u := u) (β := β)
  rw [le_div_iff₀ hL]
  rw [div_le_iff₀ hc₀] at h1
  linarith

/-- `E(R) ≤ C₀ β^{C₀ - W}`. -/
theorem Eb_R_le (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hβ : 3 ≤ β) :
    Eb c₀ C₀ β (Rr c₀ C₀ u β) ≤ C₀ * β ^ (C₀ - Wc C₀ u) := by
  have hβ0 : 0 < β := by linarith
  have h2 := W_log_le (C₀ := C₀) (u := u) (β := β) hc₀
  have h3 : Real.exp (-(c₀ * (Rr c₀ C₀ u β : ℝ)) / (1 + Real.log β ^ 2)) ≤ β ^ (-Wc C₀ u) := by
    rw [Real.rpow_def_of_pos hβ0]
    refine Real.exp_le_exp.2 ?_
    rw [neg_div]
    nlinarith
  calc Eb c₀ C₀ β (Rr c₀ C₀ u β) =
      C₀ * β ^ C₀ * Real.exp (-(c₀ * (Rr c₀ C₀ u β : ℝ)) / (1 + Real.log β ^ 2)) := rfl
    _ ≤ C₀ * β ^ C₀ * β ^ (-Wc C₀ u) := by
        gcongr
    _ = C₀ * β ^ (C₀ - Wc C₀ u) := by rw [sub_eq_add_neg, Real.rpow_add hβ0]; ring

/-- `e^{-(c₀/L)R/2} ≤ β^{-W/2}`. -/
theorem exp_R_le (hc₀ : 0 < c₀) (hβ : 3 ≤ β) :
    Real.exp (-(c₀ / (1 + Real.log β ^ 2) * Rr c₀ C₀ u β / 2)) ≤ β ^ (-(Wc C₀ u / 2)) := by
  have hβ0 : 0 < β := by linarith
  have h2 := W_log_le (C₀ := C₀) (u := u) (β := β) hc₀
  rw [Real.rpow_def_of_pos hβ0]
  refine Real.exp_le_exp.2 ?_
  have : c₀ / (1 + Real.log β ^ 2) * (Rr c₀ C₀ u β : ℝ) = c₀ * (Rr c₀ C₀ u β : ℝ) / (1 + Real.log β ^ 2) := by
    ring
  rw [this]
  nlinarith

end Bounds

end YMFlow.M2.Proofs.GaussAverage
