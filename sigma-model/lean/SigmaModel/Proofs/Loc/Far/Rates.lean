module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale and time-step inequalities for the far derivative (L2990–L2996, L3017–L3021). -/

public section

namespace SigmaModel.LocFar

theorem walkScaleBound {b : ℝ} {M D : ℕ} (hb : 100 ≤ b) (hD : 5 ≤ D)
    (hM : (M : ℝ) ≤ 5 * Real.log b ^ 2) :
    (M : ℝ) ≤ 10 * b ∧ (M : ℝ) ^ 2 ≤ b ^ (D - 1) := by
  have hB : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 100).trans hb
  have hB' : 0 < b := zero_lt_one.trans_le hB
  have hlog := Real.pow_div_factorial_le_exp (Real.log b) (Real.log_nonneg hB) 2
  rw [Real.exp_log hB'] at hlog
  norm_num at hlog
  have hbM : (M : ℝ) ≤ 10 * b := hM.trans (by linarith)
  refine ⟨hbM, ?_⟩
  calc
    (M : ℝ) ^ 2 ≤ (10 * b) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbM 2
    _ ≤ b ^ 4 := by
      have hb2 : 100 ≤ b ^ 2 := hb.trans (by
        simpa using pow_le_pow_right₀ hB (show 1 ≤ 2 by decide))
      nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg b)]
    _ ≤ _ := pow_le_pow_right₀ hB (by omega)

theorem inverseStrength {b u : ℝ} (hb : 1 ≤ b) (hu : (Real.sqrt b)⁻¹ ≤ u) :
    b⁻¹ ≤ u := by
  have hB : 0 < b := zero_lt_one.trans_le hb
  have hsq : Real.sqrt b ≤ b := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hB.le, by nlinarith⟩
  exact (inv_le_inv₀ hB (Real.sqrt_pos.2 hB)).2 hsq |>.trans hu

theorem timeStepSmall {a b ε u R : ℝ} (ha : 0 < a) (hε : 0 < ε) (hb : 1 ≤ b)
    (hu : b⁻¹ ≤ u) (hr : b ^ 2 ≤ R) (r : ℕ) (hb₀ : 8 * r / (a * ε) ≤ b) :
    (r : ℝ) * Real.exp (-(a * R)) ≤ ε * u / 8 := by
  have hB : 0 < b := zero_lt_one.trans_le hb
  have hR : 0 < R := (sq_pos_of_pos hB).trans_le hr
  have hea : a * R ≤ Real.exp (a * R) := by linarith [Real.add_one_le_exp (a * R)]
  have hInv := (inv_le_inv₀ (Real.exp_pos (a * R)) (mul_pos ha hR)).2 hea
  have hInv' := (inv_le_inv₀ (mul_pos ha hR) (mul_pos ha (sq_pos_of_pos hB))).2
    (mul_le_mul_of_nonneg_left hr ha.le)
  have h := mul_le_mul_of_nonneg_left (hInv.trans hInv') (Nat.cast_nonneg r)
  rw [← Real.exp_neg] at h
  refine h.trans ?_
  calc
    _ ≤ ε * b⁻¹ / 8 := by
      have hB₀ := (div_le_iff₀ (mul_pos ha hε)).mp hb₀
      rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos ha (sq_pos_of_pos hB))]
      have he : ε * b⁻¹ / 8 * (a * b ^ 2) = b * (a * ε) / 8 := by field_simp
      rw [he]
      linarith
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hε.le) (by norm_num)

theorem dividedExponential (r : ℕ) (a R : ℝ) :
    Real.exp (-((r + 1 : ℕ) * a * R)) / (Real.exp (-(a * R))) ^ r = Real.exp (-(a * R)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  push_cast
  ring

/-- A stronger exponential at a shorter decay length is bounded by the common time rate. -/
theorem exponentialRate {c a R l m : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (_hm : 0 < m)
    (h : a ≤ c) (h' : R ≤ l / m) :
    Real.exp (-c * l / m) ≤ Real.exp (-(a * R)) := by
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc, neg_mul]
  exact neg_le_neg (mul_le_mul h h' hR hc)

theorem sumExponentials {A B b u v w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 1 ≤ b)
    (hu : Real.exp u ≤ Real.exp w) (hv : Real.exp v ≤ Real.exp w) :
    A * Real.exp u + B * b ^ 5 * Real.exp v ≤ (A + B) * b ^ 5 * Real.exp w := by
  have h₁ := mul_le_mul_of_nonneg_left hu hA
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ B * b ^ 5 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 5))
    (show 0 ≤ A * Real.exp w by positivity)
  nlinarith

end SigmaModel.LocFar
