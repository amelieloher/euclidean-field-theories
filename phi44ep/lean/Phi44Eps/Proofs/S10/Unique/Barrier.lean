module

public import Phi44Eps.Defs.S10.Weights
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The weight and the scalar equation in the proof of Proposition 10.1

Paper `paper/phi44eps.tex`, lines 3518–3528. The weight is `w(R) = min(R^a, s/R)` on the window `1 ≤ R < s`, and `1/w(R) ≤ R^{-a} + R/s`. The paper integrates the scalar equation (e.fix.scalar). Here the solution is compared
with a multiple of `R^{-a} + R/s`: where the two are equal, the solution grows more slowly.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedUnique

/-- The upper bound `R^{-a} + R/s` of `1/w(R)`. -/
@[expose] noncomputable def spread (a s R : ℝ) : ℝ := R ^ (-a) + R / s

/-- The weight `w(R) = min(R^a, s/R)` (line 3520). -/
@[expose] noncomputable def windowWeight (a s R : ℝ) : ℝ := min (R ^ a) (s / R)

variable {a s R : ℝ}

theorem spread_pos (hs : 0 < s) (hR : 0 < R) : 0 < spread a s R := add_pos (Real.rpow_pos_of_pos hR _) (div_pos hR hs)

theorem windowWeight_pos (hs : 0 < s) (hR : 0 < R) : 0 < windowWeight a s R := lt_min (Real.rpow_pos_of_pos hR _) (div_pos hs hR)

theorem one_le_windowWeight_mul_spread (hs : 0 < s) (hR : 0 < R) : 1 ≤ windowWeight a s R * spread a s R := by
  have h1 : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have h2 : 0 < s / R := div_pos hs hR
  have e1 : R ^ a * R ^ (-a) = 1 := by rw [Real.rpow_neg hR.le, mul_inv_cancel₀ h1.ne']
  have e2 : s / R * (R / s) = 1 := by field_simp
  have h3 : 0 ≤ R ^ (-a) := Real.rpow_nonneg hR.le _
  have h4 : 0 ≤ R / s := (div_pos hR hs).le
  rw [windowWeight, spread, mul_add]
  rcases min_choice (R ^ a) (s / R) with h | h <;> rw [h]
  · linarith [mul_nonneg h1.le h4]
  · linarith [mul_nonneg h2.le h3]

theorem windowWeight_mul_spread_le (hs : 0 < s) (hR : 0 < R) : windowWeight a s R * spread a s R ≤ 2 := by
  have h1 : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have e1 : R ^ a * R ^ (-a) = 1 := by rw [Real.rpow_neg hR.le, mul_inv_cancel₀ h1.ne']
  have e2 : s / R * (R / s) = 1 := by field_simp
  rw [windowWeight, spread, mul_add]
  have h3 := mul_le_mul_of_nonneg_right (min_le_left (R ^ a) (s / R)) (Real.rpow_nonneg hR.le (-a))
  have h4 := mul_le_mul_of_nonneg_right (min_le_right (R ^ a) (s / R)) (div_pos hR hs).le
  linarith

theorem windowWeight_one (hs : 1 < s) : windowWeight a s 1 = 1 := by
  rw [windowWeight, Real.one_rpow, div_one, min_eq_left hs.le]

theorem windowWeight_mul_div_le (hs : 0 < s) (hR : 0 < R) : windowWeight a s R * (R / s) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_pos hR hs).le).trans_eq (by field_simp)

theorem mem_window (hs : 0 < s) : R ∈ lengthWindow (ENNReal.ofReal s) ↔ 1 ≤ R ∧ R < s := by
  rw [lengthWindow, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff hs]

/-- `min(R^a, s/R)` is a weight of the comparison if `0 ≤ a ≤ θ` (line 3520). -/
theorem isComparisonWeight_windowWeight {θ : ℝ} (ha : 0 ≤ a) (haθ : a ≤ θ) (hs : 1 < s) : IsComparisonWeight θ (ENNReal.ofReal s) (windowWeight a s) := by
  have hs0 : 0 < s := one_pos.trans hs
  have hpos {R : ℝ} (hR : R ∈ lengthWindow (ENNReal.ofReal s)) : 0 < R := one_pos.trans_le ((mem_window hs0).1 hR).1
  refine ⟨fun R hR => windowWeight_pos hs0 (hpos hR), ⟨s, fun R hR => ?_⟩, fun R hR => ?_, fun r hr R hR h => ?_, fun r hr R hR h => ?_⟩
  · exact (min_le_right _ _).trans (div_le_self hs0.le ((mem_window hs0).1 hR).1)
  · have h0 := hpos hR
    have h1 : ContinuousAt (fun r : ℝ => r ^ a) R := Real.continuousAt_rpow_const _ _ (Or.inl h0.ne')
    have h2 : ContinuousAt (fun r : ℝ => s / r) R := continuousAt_const.div continuousAt_id h0.ne'
    have h3 : ContinuousAt (windowWeight a s) R := Filter.Tendsto.min h1 h2
    exact h3.continuousWithinAt
  · have hr0 := hpos hr
    have hR0 := hpos hR
    rw [le_div_iff₀ (windowWeight_pos hs0 hr0)]
    have h1 : 0 ≤ r / R := (div_pos hr0 hR0).le
    have h2 : r / R ≤ 1 := (div_le_one hR0).2 h
    refine le_min ?_ ?_
    · have h3 : r ^ a ≤ R ^ a := Real.rpow_le_rpow hr0.le h ha
      have h4 : 0 ≤ r ^ a := Real.rpow_nonneg hr0.le a
      calc r / R * windowWeight a s r ≤ r / R * r ^ a := mul_le_mul_of_nonneg_left (min_le_left _ _) h1
        _ ≤ 1 * r ^ a := mul_le_mul_of_nonneg_right h2 h4
        _ ≤ R ^ a := by rwa [one_mul]
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h1).trans_eq (by field_simp)
  · have hr0 := hpos hr
    have hR0 := hpos hR
    rw [div_le_iff₀ (windowWeight_pos hs0 hr0)]
    have h1 : 1 ≤ R / r := (one_le_div hr0).2 h
    have h2 : 1 ≤ (R / r) ^ θ := Real.one_le_rpow h1 (ha.trans haθ)
    rw [windowWeight, windowWeight, mul_min_of_nonneg _ _ (zero_le_one.trans h2)]
    refine min_le_min ?_ ?_
    · have h3 : R ^ a = (R / r) ^ a * r ^ a := by rw [← Real.mul_rpow (div_pos hR0 hr0).le hr0.le, div_mul_cancel₀ _ hr0.ne']
      rw [h3]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 haθ) (Real.rpow_nonneg hr0.le a)
    · have h3 : s / R ≤ s / r := div_le_div_of_nonneg_left hs0.le hr0 h
      exact h3.trans (le_mul_of_one_le_left (div_pos hs0 hr0).le h2)

private theorem hasDerivAt_spread (hR : 0 < R) : HasDerivAt (spread a s) (R⁻¹ * (-a * R ^ (-a) + R / s)) R := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ (-a)) (-a * R ^ (-a - 1)) R := Real.hasDerivAt_rpow_const (Or.inl hR.ne')
  have h2 : HasDerivAt (fun r : ℝ => r / s) (1 / s) R := (hasDerivAt_id R).div_const s
  refine (h1.add h2).congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  field_simp

private theorem le_spread {c D f : ℝ → ℝ} {M A : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : ∀ R, 1 ≤ R → R < s → c R ≤ -(2 * a))
    (hf : ∀ R, 1 ≤ R → R < s → f R ≤ M * spread a s R) (hD : ∀ R, 1 ≤ R → R < s → HasDerivAt D (R⁻¹ * (c R * D R + f R)) R)
    (hA : M < a * A) (hA0 : 0 < A) (hA1 : D 1 ≤ A) (h1 : 1 ≤ R) (h2 : R < s) : D R ≤ A * spread a s R := by
  have hpos {x : ℝ} (hx : x ∈ Icc 1 R) : 0 < x := one_pos.trans_le hx.1
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := D) (B := fun R => A * spread a s R) (a := 1) (b := R)
    (f' := fun R => R⁻¹ * (c R * D R + f R)) (B' := fun R => A * (R⁻¹ * (-a * R ^ (-a) + R / s)))
    (fun x hx => (hD x hx.1 (hx.2.trans_lt h2)).continuousAt.continuousWithinAt) (fun x hx => (hD x hx.1 (hx.2.trans h2)).hasDerivWithinAt) ?_
    (fun x hx => ((hasDerivAt_spread (hpos hx)).const_mul A).continuousAt.continuousWithinAt)
    (fun x hx => ((hasDerivAt_spread (hpos ⟨hx.1, hx.2.le⟩)).const_mul A).hasDerivWithinAt) (fun x hx he => ?_) ⟨h1, le_rfl⟩
  · have h3 : 1 ≤ spread a s 1 := by
      rw [spread, Real.one_rpow]
      linarith [div_pos one_pos hs]
    exact hA1.trans (le_mul_of_one_le_right hA0.le h3)
  · have hx0 : 0 < x := one_pos.trans_le hx.1
    have hxs := hx.2.trans h2
    have hv := spread_pos (a := a) hs hx0
    have h3 := mul_le_mul_of_nonneg_right (hc x hx.1 hxs) (mul_pos hA0 hv).le
    have h4 := hf x hx.1 hxs
    have h5 := mul_lt_mul_of_pos_right hA hv
    have h6 : 0 ≤ A * ((1 + a) * (x / s)) := by positivity
    have h7 : c x * D x + f x < A * (-a * x ^ (-a) + x / s) := by
      rw [he]
      have e : A * (-a * x ^ (-a) + x / s) = -(a * A * spread a s x) + A * ((1 + a) * (x / s)) := by rw [spread]; ring
      rw [e]
      linarith
    calc x⁻¹ * (c x * D x + f x) < x⁻¹ * (A * (-a * x ^ (-a) + x / s)) := mul_lt_mul_of_pos_left h7 (inv_pos.2 hx0)
      _ = _ := by ring

/-- **The scalar equation with a damping term.** If `R D' = c D + f` with `c ≤ -2a` and `|f| ≤ M (R^{-a} + R/s)`, then `|D| ≤ (M/a + |D(1)| + 1)(R^{-a} + R/s)`. -/
theorem abs_le_spread {c D f : ℝ → ℝ} {M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hs : 0 < s) (hc : ∀ R, 1 ≤ R → R < s → c R ≤ -(2 * a))
    (hf : ∀ R, 1 ≤ R → R < s → |f R| ≤ M * spread a s R) (hD : ∀ R, 1 ≤ R → R < s → HasDerivAt D (R⁻¹ * (c R * D R + f R)) R)
    (h1 : 1 ≤ R) (h2 : R < s) : |D R| ≤ (M / a + |D 1| + 1) * spread a s R := by
  have hMa : 0 ≤ M / a := div_nonneg hM ha.le
  have hA0 : 0 < M / a + |D 1| + 1 := by positivity
  have hA : M < a * (M / a + |D 1| + 1) := by
    have e : a * (M / a + |D 1| + 1) = M + a * (|D 1| + 1) := by
      field_simp
      ring
    rw [e]
    exact lt_add_of_pos_right M (by positivity)
  refine abs_le'.2 ⟨?_, ?_⟩
  · exact le_spread ha hs hc (fun R h h' => (le_abs_self _).trans (hf R h h')) hD hA hA0 (by linarith [le_abs_self (D 1)]) h1 h2
  · refine le_spread (D := fun R => -D R) (f := fun R => -f R) ha hs hc (fun R h h' => (neg_le_abs _).trans (hf R h h')) (fun R h h' => ?_) hA hA0
      (by linarith [neg_le_abs (D 1)]) h1 h2
    exact (hD R h h').neg.congr_deriv (by ring)

end Phi44Eps.Proofs.FixedUnique
