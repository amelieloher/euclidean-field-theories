module

public import SigmaModel.Proofs.Grad.PairCancellation

/-!
# Quadratic identities for GradVelocityMassPair
Signed polarization and the velocity dependence of the area, P2:L3384–3401.
-/

@[expose] public section

namespace SigmaModel.GradVelocityMassPair

open Grad

noncomputable section

/-- The within-row quadratic bracket of P2:L3386, with signed coefficients. -/
def bracket {Y E : Type} [Fintype Y] [Sub E]
    (p : Y → ℝ) (V : Y → E) (F : E → ℝ) : ℝ :=
  (∑ Y, ∑ Z, p Y * p Z * F (V Y - V Z)) / 2

/-- Polarization of the norm with signed coefficients of total mass one. -/
theorem norm_bracket {Y E : Type} [Fintype Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : Y → ℝ) (hp : ∑ Y, p Y = 1) (V : Y → E) :
    ‖∑ Y, p Y • V Y‖ ^ 2 = (∑ Y, p Y * ‖V Y‖ ^ 2) -
      bracket p V (fun v => ‖v‖ ^ 2) := by
  let A := ∑ Y, p Y • V Y
  have h : (∑ Y, ∑ Z, p Y * p Z * ‖V Y - V Z‖ ^ 2) =
      2 * (∑ Y, p Y * ‖V Y‖ ^ 2) - 2 * inner ℝ A A := by
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, A, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    simp_rw [show ∀ i j, p i * p j * ‖V i‖ ^ 2 =
        (p i * ‖V i‖ ^ 2) * p j by intros; ring,
      show ∀ i j, p i * p j * ‖V j‖ ^ 2 = p i * (p j * ‖V j‖ ^ 2) by intros; ring,
      show ∀ i j, p i * p j * (2 * inner ℝ (V i) (V j)) =
        2 * (p i * (p j * inner ℝ (V i) (V j))) by intros; ring]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul, mul_one]
    simp_rw [real_inner_comm (V _) (V _)] at ⊢
    ring
  unfold bracket
  rw [h, real_inner_self_eq_norm_sq]
  ring

private def areaBilinear {n : ℕ} (u : Amb n) : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  ‖u‖ ^ 2 • innerₗ (Amb n) - (innerₗ (Amb n) u).smulRight (innerₗ (Amb n) u)

private theorem areaBilinear_apply {n : ℕ} (u s t : Amb n) :
    areaBilinear u s t = ‖u‖ ^ 2 * inner ℝ s t - inner ℝ u s * inner ℝ u t := by
  simp [areaBilinear]

/-- The area version of the signed pair identity at P2:L3396. -/
theorem area_polarization {Y : Type} [Fintype Y] {n : ℕ}
    (p p' : Y → ℝ) (hp : ∑ Y, p Y = 1) (hp' : ∑ Y, p' Y = 1)
    (V : Y → Amb n) (u : Amb n) :
    (∑ Y, ∑ Z, p Y * p' Z * area u (V Y - V Z)) =
      area u ((∑ Z, p' Z • V Z) - ∑ Y, p Y • V Y) +
        bracket p V (area u) + bracket p' V (area u) := by
  have hsym (s t : Amb n) : areaBilinear u s t = areaBilinear u t s := by
    simp only [areaBilinear_apply]
    rw [real_inner_comm s t, mul_comm (inner ℝ u s) (inner ℝ u t)]
  have hdiag (s : Amb n) : areaBilinear u s s = area u s := by
    simp only [areaBilinear_apply, real_inner_self_eq_norm_sq, area, pow_two]
  have h := GradPairPolarization.proof _ _ (areaBilinear u) hsym p p' hp hp' V
  simp only [hdiag] at h
  rw [bracket, bracket, h]
  have rev (s t : Amb n) : area u (s - t) = area u (t - s) := by
    unfold area
    rw [norm_sub_rev s t]
    simp only [inner_sub_right]
    ring
  rw [rev (∑ Y, p Y • V Y)]

/-- Varying the first argument of the area costs two powers of the chord. -/
theorem abs_area_sub_le {n : ℕ} (u v s : Amb n) :
    |area u s - area v s| ≤
      2 * ‖s‖ ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hn : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity)
  have hi : |inner ℝ u s ^ 2 - inner ℝ v s ^ 2| ≤
      (‖u‖ + ‖v‖) * ‖u - v‖ * ‖s‖ ^ 2 := by
    rw [show inner ℝ u s ^ 2 - inner ℝ v s ^ 2 =
      (inner ℝ u s + inner ℝ v s) * inner ℝ (u - v) s by rw [inner_sub_left]; ring,
      abs_mul]
    calc
      _ ≤ (‖u‖ * ‖s‖ + ‖v‖ * ‖s‖) * (‖u - v‖ * ‖s‖) :=
        mul_le_mul ((abs_add_le ..).trans (add_le_add
          (abs_real_inner_le_norm u s) (abs_real_inner_le_norm v s)))
          (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold area
  rw [show ‖u‖ ^ 2 * ‖s‖ ^ 2 - inner ℝ u s ^ 2 -
    (‖v‖ ^ 2 * ‖s‖ ^ 2 - inner ℝ v s ^ 2) =
      (‖u‖ ^ 2 - ‖v‖ ^ 2) * ‖s‖ ^ 2 - (inner ℝ u s ^ 2 - inner ℝ v s ^ 2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖s‖)]
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖s‖)]

end
end SigmaModel.GradVelocityMassPair
