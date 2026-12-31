module

public import SigmaModel.Proofs.Exp.WeightFactor.Geometry
public import SigmaModel.Proofs.Exp.WeightFactor.Inverse

/-! # Window normalisation perturbations for WeightFactorContinuity (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The local window normalisation has the integrated resolvent modulus. -/
theorem nu_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {cs Cs a t : ℝ} (hc : 0 < cs) (ht : 0 ≤ t)
    (hA : IsWindowPrecision X.prec X.T.dist cs Cs a X.range)
    (hD : IsWindowPrecision Y.prec X.T.dist cs Cs a X.range)
    (hAD : ∀ i j, |X.prec i j - Y.prec i j| ≤ t)
    (B : Finset G') (m : Finset (Mark G G')) (x : G) :
    |X.nu B m x - Y.nu B m x| ≤ |((n : ℝ) - 1) / 2| *
      ((X.free B m).card ^ 2 * ((min cs 1)⁻¹) ^ 2 * t * (Real.pi / 2)) := by
  classical
  have hT : Y.T = X.T := by rw [h.same]
  have hr : Y.range = X.range := by rw [h.same]; rfl
  unfold StepOn.nu
  rw [← h.free B m, hT, hr, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (windowLog_difference hA hD hc ht hAD (X.free B m) x)
    (abs_nonneg _)

section Covariance

open ObsWindow
open scoped Matrix

variable {V : Type} [DecidableEq V]
    {A D d : V → V → ℝ} {cs Cs a r t : ℝ}

theorem windowInv_abs (hA : IsWindowPrecision A d cs Cs a r) (hc : 0 < cs)
    (E : Finset V) (v : ℝ) (hv : 0 ≤ v) (x y : V) :
    |windowInv A d E r v y x| ≤ (cs + v)⁻¹ := by
  let S := window d E r x
  by_cases he : y ∈ S ∧ x ∈ S
  · rw [windowInv_apply he.1 he.2]
    exact inverse_entry_bound (precision_posDef hA hc S v hv).det_pos.ne'.isUnit
      (by linarith) (precision_coercive hA S v) _ _
  · rw [windowInv_zero he, abs_zero]
    positivity

theorem windowCov_abs (hA : IsWindowPrecision A d cs Cs a r) (hc : 0 < cs)
    (E : Finset V) (v : ℝ) (hv : 0 ≤ v) (x y : V) :
    |windowCov A d E r v x y| ≤ (cs + v)⁻¹ := by
  unfold windowCov
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have h1 := windowInv_abs hA hc E v hv x y
  have h2 := windowInv_abs hA hc E v hv y x
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    ((abs_add_le _ _).trans (by linarith))

/-- The covariance difference inherits the same resolvent decay as each window inverse. -/
theorem windowCov_difference (hA : IsWindowPrecision A d cs Cs a r)
    (hD : IsWindowPrecision D d cs Cs a r) (hc : 0 < cs) (ht : 0 ≤ t)
    (hAD : ∀ i j, |A i j - D i j| ≤ t) (E : Finset V) (v : ℝ) (hv : 0 ≤ v)
    (x y : V) :
    |windowCov A d E r v x y - windowCov D d E r v x y| ≤
      (E.card : ℝ)^2 * ((cs + v)⁻¹)^2 * t := by
  unfold windowCov
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [show windowInv A d E r v x y + windowInv A d E r v y x -
      (windowInv D d E r v x y + windowInv D d E r v y x) =
      (windowInv A d E r v x y - windowInv D d E r v x y) +
      (windowInv A d E r v y x - windowInv D d E r v y x) by ring]
  exact (abs_add_le _ _).trans (by
    linarith [windowInv_difference hA hD hc ht hAD E x y v hv,
      windowInv_difference hA hD hc ht hAD E y x v hv])

/-- A fixed free-set defect varies continuously, with a resolvent majorant for its difference. -/
theorem windowDefect_difference (hA : IsWindowPrecision A d cs Cs a r)
    (hD : IsWindowPrecision D d cs Cs a r) (hc : 0 < cs) (ht : 0 ≤ t)
    (hAD : ∀ i j, |A i j - D i j| ≤ t) {B : ℝ} (hB : 0 ≤ B)
    (hDb : ∀ i j, |D i j| ≤ B)
    (E : Finset V) (v : ℝ) (hv : 0 ≤ v) (x y : V) :
    |windowDefect A d E r v x y - windowDefect D d E r v x y| ≤
      E.card * (t * (cs + v)⁻¹ + (B + v) * ((E.card : ℝ)^2 * ((cs + v)⁻¹)^2 * t)) := by
  unfold windowDefect
  split
  · rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow (z : V) :
        |(A x z + if x = z then v else 0) * windowCov A d E r v z y -
          (D x z + if x = z then v else 0) * windowCov D d E r v z y| ≤
        t * (cs + v)⁻¹ + (B + v) * ((E.card : ℝ)^2 * ((cs + v)⁻¹)^2 * t) := by
      let w : ℝ := if x = z then v else 0
      change |(A x z + w) * windowCov A d E r v z y -
        (D x z + w) * windowCov D d E r v z y| ≤ _
      rw [show (A x z + w) * windowCov A d E r v z y -
        (D x z + w) * windowCov D d E r v z y =
        (A x z - D x z) * windowCov A d E r v z y +
          (D x z + w) * (windowCov A d E r v z y - windowCov D d E r v z y) by ring]
      have hw : |w| ≤ v := by dsimp [w]; split <;> simp [abs_of_nonneg hv, hv]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (hAD x z) (windowCov_abs hA hc E v hv z y)
        (abs_nonneg _) ht)
        (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hDb x z) hw))
          (windowCov_difference hA hD hc ht hAD E v hv z y) (abs_nonneg _) (by positivity))
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := E) (fun z _ => hrow z)
  · rw [sub_self, abs_zero]
    positivity

end Covariance
end SigmaModel.WeightFactor
