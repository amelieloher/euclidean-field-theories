module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic remainder for real powers

Used for the speed expansion at L5033–L5038 and L5055.
-/

public section

namespace SigmaModel.CostAngleSpeed

open Set

private theorem power_deriv_bound (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      |p * x ^ (p - 1) - p| ≤ C * |x - 1| := by
  have hc : ContinuousOn (fun x : ℝ => p * (p - 1) * x ^ (p - 2))
      (Icc (1 / 2) 2) := by
    apply ContinuousOn.mul continuousOn_const
    intro x hx
    exact (Real.continuousAt_rpow_const x (p - 2) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 0 M, le_max_left .., ?_⟩
  intro x hx
  have hD (y : ℝ) (hy : y ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivWithinAt (fun t : ℝ => p * t ^ (p - 1))
        (p * (p - 1) * y ^ (p - 2)) (Icc (1 / 2) 2) y := by
    have h := (Real.hasDerivAt_rpow_const (p := p - 1)
      (x := y) (Or.inl (by linarith [hy.1]))).const_mul p
    rw [show p - 1 - 1 = p - 2 by ring, ← mul_assoc] at h
    exact h.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun y hy => (hM y hy).trans (le_max_right 0 M)) (convex_Icc ..)
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num) hx
  simpa only [Real.one_rpow, mul_one, Real.norm_eq_abs] using h

/-- Uniform quadratic remainder of x^p at one on [0,2] for p ≥ 1. -/
theorem power_quadratic_remainder (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |x ^ p - 1 - p * (x - 1)| ≤ C * (x - 1) ^ 2 := by
  obtain ⟨M, hM, hder⟩ := power_deriv_bound p
  refine ⟨max M (4 * (1 + p)), hM.trans (le_max_left ..), ?_⟩
  intro x hx hx₂
  by_cases hx₁ : x < 1 / 2
  · have hp₀ : 0 ≤ p := by linarith
    have hpow₀ : 0 ≤ x ^ p := Real.rpow_nonneg hx _
    have hpow₁ : x ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow hx (show x ≤ 1 by linarith) hp₀
    have herr : |x ^ p - 1 - p * (x - 1)| ≤ 1 + p := by
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hp₀ hx, mul_nonneg hp₀ (show 0 ≤ 1 - x by linarith)]
    have hs : 1 / 4 ≤ (x - 1) ^ 2 := by nlinarith
    calc
      _ ≤ 1 + p := herr
      _ ≤ (4 * (1 + p)) * (x - 1) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * (1 + p) by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  have hx' : x ∈ Icc (1 / 2 : ℝ) 2 := ⟨le_of_not_gt hx₁, hx₂⟩
  let s := uIcc (1 : ℝ) x
  have hsub : s ⊆ Icc (1 / 2 : ℝ) 2 := by
    intro y hy
    change min 1 x ≤ y ∧ y ≤ max 1 x at hy
    exact ⟨(le_min (by norm_num) hx'.1).trans hy.1,
      hy.2.trans (max_le (by norm_num) hx'.2)⟩
  have hD (y : ℝ) (hy : y ∈ s) :
      HasDerivWithinAt (fun t : ℝ => t ^ p - 1 - p * (t - 1))
        (p * y ^ (p - 1) - p) s y := by
    have h := Real.hasDerivAt_rpow_const (p := p) (x := y)
      (Or.inl (by linarith [(hsub hy).1]))
    have h' := ((h.sub_const 1).sub (((hasDerivAt_id y).sub_const 1).const_mul p))
    have he : ((fun t : ℝ => t ^ p - 1) - fun t => p * (id t - 1)) =
        (fun t : ℝ => t ^ p - 1 - p * (t - 1)) := by ext t; simp
    rw [he] at h'
    simpa using h'.hasDerivWithinAt (s := s)
  have hB (y : ℝ) (hy : y ∈ s) : ‖p * y ^ (p - 1) - p‖ ≤ M * |x - 1| := by
    rw [Real.norm_eq_abs]
    apply (hder y (hsub hy)).trans
    apply mul_le_mul_of_nonneg_left _ hM
    change min 1 x ≤ y ∧ y ≤ max 1 x at hy
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, max_eq_right h] at hy
      rw [abs_of_nonneg (by linarith : 0 ≤ y - 1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hy.2]
    · rw [min_eq_right h, max_eq_left h] at hy
      rw [abs_of_nonpos (by linarith : y - 1 ≤ 0), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hy.1]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Icc ..) (left_mem_uIcc : (1 : ℝ) ∈ s) (right_mem_uIcc : x ∈ s)
  simp only [Real.one_rpow, sub_self, mul_zero, Real.norm_eq_abs, sub_zero] at h
  calc
    _ ≤ M * |x - 1| * |x - 1| := h
    _ = M * (x - 1) ^ 2 := by rw [mul_assoc, ← pow_two, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)

end SigmaModel.CostAngleSpeed
