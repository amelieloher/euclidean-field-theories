module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Covariance
public import SigmaModel.Proofs.Grad.PositiveForms.Geometry

/-!
# Aligning covariance projections for GradVelocityExpansion
P2:L3371,L3376. Both tangent projections can be read at the same base spin.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityExpansion

open Bg GradVelocityPositiveForms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

theorem projection_idempotent (e : Sph n) (s : Amb n) :
    projection e (projection e s) = projection e s := by
  have h : inner ℝ (e : Amb n) (projection e s) = 0 := by
    simp [spinProj, inner_sub_right, real_inner_smul_right]
  change spinProj (e : Amb n) (projection e s) = _
  rw [spinProj, h, zero_smul, sub_zero]

theorem align_covariance {Z W : Ω → Amb n} {e a b : Sph n} {c E : ℝ}
    (h : ∀ s t : Amb n, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      |(∫ z, inner ℝ s (Z z) * inner ℝ t (W z) ∂μ) -
        c*inner ℝ s (projection a (projection b t))| ≤ E)
    (s t : Amb n) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    |(∫ z, inner ℝ s (Z z) * inner ℝ t (W z) ∂μ) - c*inner ℝ s (projection e t)| ≤
      E + 2 * |c| *(‖(a : Amb n)-e‖+‖(b : Amb n)-e‖) := by
  have hP : ‖projection a (projection b t)-projection e t‖ ≤
      2*(‖(a : Amb n)-e‖+‖(b : Amb n)-e‖) := by
    have h₁ := projection_sub_bound a e (projection b t)
    have h₂ := projection_le e (projection b t-projection e t)
    rw [map_sub, projection_idempotent] at h₂
    have h₃ := projection_sub_bound b e t
    have h₄ : ‖projection b t‖ ≤ 1 := (projection_le b t).trans ht
    refine (norm_sub_le_norm_sub_add_norm_sub _ (projection e (projection b t)) _).trans ?_
    have h₅ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*‖(a : Amb n)-e‖) h₄
    have h₆ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*‖(b : Amb n)-e‖) ht
    linarith only [h₁, h₂, h₃, h₅, h₆]
  have hi : |inner ℝ s (projection a (projection b t)-projection e t)| ≤
      2*(‖(a : Amb n)-e‖+‖(b : Amb n)-e‖) := by
    refine (abs_real_inner_le_norm ..).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hP
  let I := ∫ z, inner ℝ s (Z z) * inner ℝ t (W z) ∂μ
  have he : I-c*inner ℝ s (projection e t) =
      (I-c*inner ℝ s (projection a (projection b t))) +
        c*inner ℝ s (projection a (projection b t)-projection e t) := by
    rw [inner_sub_right]
    ring
  change |I-c*inner ℝ s (projection e t)| ≤ _
  rw [he]
  refine (abs_add_le ..).trans (add_le_add (h s t hs ht) ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_eq (by ring)

theorem square_covariance_rescale {Z : Ω → Amb n} {J : Amb n →L[ℝ] Amb n} {c E : ℝ}
    (h : ∀ s : Amb n, ‖s‖ ≤ 1 →
      |(∫ z, inner ℝ s (Z z)^2 ∂μ)-c*inner ℝ s (J s)| ≤ E) (s : Amb n) :
    |(∫ z, inner ℝ s (Z z)^2 ∂μ)-c*inner ℝ s (J s)| ≤ E*‖s‖^2 := by
  by_cases hs : s = 0
  · simp [hs]
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set u := ‖s‖⁻¹ • s
  have he : s = ‖s‖ • u := by simp [u, smul_smul, hs'.ne']
  have hu : ‖u‖ ≤ 1 := by simp [u, norm_smul, hs'.ne']
  have hval : (∫ z, inner ℝ s (Z z)^2 ∂μ)-c*inner ℝ s (J s) =
      ‖s‖^2*((∫ z, inner ℝ u (Z z)^2 ∂μ)-c*inner ℝ u (J u)) := by
    conv_lhs => rw [he]
    simp only [real_inner_smul_left, map_smul, real_inner_smul_right, mul_pow,
      integral_const_mul]
    ring
  rw [hval, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h u hu) (sq_nonneg _)).trans_eq (mul_comm ..)

end SigmaModel.GradVelocityExpansion
