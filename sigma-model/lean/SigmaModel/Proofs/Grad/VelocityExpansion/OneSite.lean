module

public import SigmaModel.Proofs.Grad.VelocityExpansion.QuadraticMoments

/-!
# The one-site expansion for GradVelocityExpansion
P2:L3361–3374. The mean contributes d directions and the rotating fluctuation restores one.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg GradVelocityPositiveForms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

/-- The one-site moments needed after replacing the tangent projection by the base projection. -/
structure SiteMoments (μ : Measure Ω) (Z v : Ω → Amb (d+1)) (e u t : Amb (d+1))
    (c E A R N : ℝ) : Prop where
  coordinate : MemLp Z 2 μ
  velocity : MemLp v 2 μ
  covariance : ∀ s : Amb (d+1),
    |(∫ z, inner ℝ s (Z z)^2 ∂μ) - c * inner ℝ s (spinProj e s)| ≤ E * ‖s‖^2
  centered : MomentBound μ 2 (fun z => v z-t) A
  rotating : MomentBound μ 2 (fun z => spinGenerator e u (Z z)) R
  residual : MomentBound μ 2 (fun z => v z-t-spinGenerator e u (Z z)) N

theorem rotating_second_moment {Z : Ω → Amb (d+1)} (hZ : MemLp Z 2 μ)
    {e u : Amb (d+1)} (he : ‖e‖ = 1) (hu : inner ℝ e u = 0) {c E : ℝ}
    (hc : ∀ s : Amb (d+1),
      |(∫ z, inner ℝ s (Z z)^2 ∂μ) - c * inner ℝ s (spinProj e s)| ≤ E * ‖s‖^2) :
    |(∫ z, ‖spinGenerator e u (Z z)‖^2 ∂μ) - c * ‖u‖^2| ≤ 2 * E * ‖u‖^2 := by
  have hi (s : Amb (d+1)) : Integrable (fun z => inner ℝ s (Z z)^2) μ := by
    have hm : MemLp (fun z => inner ℝ s (Z z)) 2 μ := hZ.const_inner s
    exact (hm.integrable_mul hm).congr (ae_of_all μ fun z => (pow_two _).symm)
  simp_rw [generator_norm_sq he hu]
  rw [integral_add ((hi e).const_mul _) (hi u), integral_const_mul]
  have h₁ := hc e
  have h₂ := hc u
  rw [spinProj, real_inner_self_eq_norm_sq, he] at h₁
  simp only [one_pow, one_smul, sub_self, inner_zero_right, mul_zero, sub_zero, mul_one] at h₁
  have hp : spinProj e u = u := by simp [spinProj, hu]
  rw [hp, real_inner_self_eq_norm_sq] at h₂
  rw [show ‖u‖^2 * (∫ z, inner ℝ e (Z z)^2 ∂μ) + (∫ z, inner ℝ u (Z z)^2 ∂μ) -
      c * ‖u‖^2 = ‖u‖^2 * (∫ z, inner ℝ e (Z z)^2 ∂μ) +
        ((∫ z, inner ℝ u (Z z)^2 ∂μ) - c * ‖u‖^2) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖u‖), h₂]

theorem site_expansion [IsProbabilityMeasure μ] {Z v : Ω → Amb (d+1)}
    {e u t : Amb (d+1)} (he : ‖e‖ = 1) (hu : inner ℝ e u = 0)
    {c E A R N D : ℝ} (h : SiteMoments μ Z v e u t c E A R N)
    (hm : ‖(∫ z, (v z-t) ∂μ) + ((d : ℝ)*c/2) • t‖ ≤ D) :
    |(∫ z, ‖v z‖^2 ∂μ) - (‖t‖^2 - (d-1 : ℝ)*c*‖u‖^2)| ≤
      2*‖t‖*D + N*(A+R) + 2*E*‖u‖^2 + d * |c| *(‖t‖+‖u‖)*‖t-u‖ := by
  set m := ∫ z, (v z-t) ∂μ
  set r := m + ((d : ℝ)*c/2) • t
  set s := ∫ z, ‖v z-t‖^2 ∂μ
  set s₀ := ∫ z, ‖spinGenerator e u (Z z)‖^2 ∂μ
  have hs : |s-s₀| ≤ N*(A+R) := integral_norm_sq_sub_le h.centered h.rotating h.residual
  have hs₀ : |s₀-c*‖u‖^2| ≤ 2*E*‖u‖^2 :=
    rotating_second_moment h.coordinate he hu h.covariance
  have hr : |2 * inner ℝ t r| ≤ 2 * ‖t‖ * D := by
    rw [abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _)))
      (by norm_num)
  have ht : |(d : ℝ)*c*(‖u‖^2-‖t‖^2)| ≤ d * |c| *(‖t‖+‖u‖)*‖t-u‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sq_sub_sq, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖u‖+‖t‖)]
    calc
      _ = (d * |c| * (‖t‖+‖u‖)) * |‖u‖-‖t‖| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((abs_norm_sub_norm_le u t).trans_eq (norm_sub_rev _ _)) (by positivity)
  rw [integral_norm_sq_centered t h.velocity]
  change |‖t‖^2 + 2 * inner ℝ t m + s - (‖t‖^2 - (d-1 : ℝ)*c*‖u‖^2)| ≤ _
  have hid : ‖t‖^2 + 2*inner ℝ t m + s - (‖t‖^2 - (d-1 : ℝ)*c*‖u‖^2) =
      (2*inner ℝ t r + (s-s₀)) + (s₀-c*‖u‖^2) + d*c*(‖u‖^2-‖t‖^2) := by
    simp only [r, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hid]
  refine (abs_add_le ..).trans (add_le_add ?_ ht)
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hr hs)) hs₀)

end SigmaModel.GradVelocityExpansion

