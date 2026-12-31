module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Quadratic Taylor remainder for real powers on bounded nonnegative intervals,
used by MobProjectionStep at L5313–L5322. -/

public section

namespace SigmaModel.MobProjectionStepTools

open Set

/-- A first-order Taylor estimate on a compact nonnegative interval, including zero.
Only continuity is required away from the positive neighborhood of the expansion point. -/
theorem quadratic_taylor_on_nonneg_interval {f : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hc : ContinuousOn f (Icc 0 R))
    (hs : ∀ x ∈ Icc (1 / 2 : ℝ) R, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 R,
      |f x - (f 1 + deriv f 1 * (x - 1))| ≤ C * (x - 1) ^ 2 := by
  have hS : ContDiffOn ℝ 2 f (Icc (1 / 2 : ℝ) R) :=
    fun x hx => (hs x hx).contDiffWithinAt
  have hu := uniqueDiffOn_Icc (show (1 / 2 : ℝ) < R by linarith)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.sub (show ContinuousOn (fun x => f 1 + deriv f 1 * (x - 1)) (Icc 0 R) by fun_prop))
  refine ⟨max (max 0 B) (4 * max 0 D), by positivity, ?_⟩
  intro x hx
  by_cases h₁ : (1 / 2 : ℝ) ≤ x
  · by_cases he : (1 : ℝ) = x
    · subst x
      simp
    have hsub : uIcc (1 : ℝ) x ⊆ Icc (1 / 2 : ℝ) R := by
      intro y hy
      exact ⟨le_trans (le_min (by norm_num) h₁) hy.1,
        le_trans hy.2 (max_le hR hx.2)⟩
    obtain ⟨z, hz, hzF⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 1) he (hS.mono hsub)
    have hz' := hsub (Ioo_subset_Icc_self hz)
    have hb := hB z hz'
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hs z hz') hz', Real.norm_eq_abs] at hb
    have hOne : (1 : ℝ) ∈ uIcc (1 : ℝ) x := left_mem_uIcc
    have hDer : derivWithin f (uIcc (1 : ℝ) x) 1 = deriv f 1 :=
      ((hs 1 (hsub hOne)).differentiableAt (by norm_num)).derivWithin
        ((uniqueDiffOn_uIcc he) 1 hOne)
    have hPoly : taylorWithinEval f 1 (uIcc (1 : ℝ) x) 1 x =
        f 1 + deriv f 1 * (x - 1) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hDer]
      norm_num
      ring
    rw [hPoly] at hzF
    rw [hzF, abs_div, abs_mul, abs_pow]
    norm_num
    have hC : |iteratedDeriv 2 f z| ≤ max (max 0 B) (4 * max 0 D) :=
      hb.trans ((le_max_right 0 B).trans (le_max_left _ _))
    calc
      _ ≤ max (max 0 B) (4 * max 0 D) * (x - 1) ^ 2 / 2 := by gcongr
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  · have hC : 1 / 4 ≤ (x - 1) ^ 2 := by nlinarith
    have hb := hD x hx
    rw [Real.norm_eq_abs] at hb
    calc
      _ ≤ max 0 D := hb.trans (le_max_right _ _)
      _ ≤ (4 * max 0 D) * (x - 1) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hC (show 0 ≤ 4 * max 0 D by positivity)
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Real powers of nonnegative arguments have a uniform first-order Taylor remainder
at one, for every nonnegative exponent and every fixed upper bound. -/
theorem rpow_quadratic_taylor {r R : ℝ} (hr : 0 ≤ r) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 R,
      |x ^ r - (1 + r * (x - 1))| ≤ C * (x - 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ := quadratic_taylor_on_nonneg_interval hR
    (f := fun x => x ^ r)
    (by exact (Real.continuous_rpow_const hr).continuousOn)
    (fun x hx => Real.contDiffAt_rpow_const_of_ne (by linarith [hx.1]))
  have hd : deriv (fun x : ℝ => x ^ r) 1 = r := by
    simp
  exact ⟨C, hC, fun x hx => by simpa [hd] using h x hx⟩

/-- Powers of exponent at least one are Lipschitz on the nonnegative unit interval. -/
theorem rpow_unit_lipschitz {r x y : ℝ} (hr : 1 ≤ r)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |x ^ r - y ^ r| ≤ r * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ => t ^ r) (s := Icc 0 1)
    (fun _ _ => Real.differentiable_rpow_const hr _)
    (C := r) (fun t ht => by
      rw [Real.deriv_rpow_const, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_of_le_one_right (by linarith) (Real.rpow_le_one ht.1 ht.2 (by linarith)))
    (convex_Icc 0 1) hy hx
  simpa only [Real.norm_eq_abs] using h

end SigmaModel.MobProjectionStepTools
