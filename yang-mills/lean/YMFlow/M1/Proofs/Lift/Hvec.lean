module

public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Proofs.Lift.Per
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.SUChart.SUChart06

/-!
# Lift: the vector `h(k)` and the projection `Π(k)` (helper of Lift)

Coordinates of `Π(k) v = v - h (h*h)⁻¹ h*v`, and the elementary bounds on them.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

/-- A bound `‖v_j‖ ≤ S` gives `‖(Π v)_i‖ ≤ 5S`. -/
theorem norm_gcoef_le (k : Dir → ℝ) (v : Dir → ℂ) (S : ℝ) (hv : ∀ j, ‖v j‖ ≤ S) (hS : 0 ≤ S) :
    ‖Lib.SUChart.gcoef k v‖ ≤ 2 * S * (1 + (hsq k)⁻¹) ∧ ∀ i, ‖hvec k i * Lib.SUChart.gcoef k v‖ ≤ 4 * S := by
  by_cases h : hsq k = 0
  · have h0 := Lib.SUChart.hvec_eq_zero_of_hsq h
    simp [Lib.SUChart.gcoef, h0, h]
    positivity
  · have hpos : 0 < hsq k := lt_of_le_of_ne (Lib.Misc.hsq_nonneg k) (Ne.symm h)
    have hd : ‖star (hvec k) ⬝ᵥ v‖ ≤ ∑ j, ‖hvec k j‖ * S := by
      unfold dotProduct
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Pi.star_apply, norm_star]
      exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    have hn : ‖Lib.SUChart.gcoef k v‖ = (hsq k)⁻¹ * ‖star (hvec k) ⬝ᵥ v‖ := by
      unfold Lib.SUChart.gcoef
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    constructor
    · rw [hn]
      have hj : ∀ j, ‖hvec k j‖ ≤ (1 + (hsq k)⁻¹) / 2 * hsq k := by
        intro j
        have h1 := Lib.SUChart.normSq_hvec_le k j
        rw [Complex.normSq_eq_norm_sq] at h1
        have hx := norm_nonneg (hvec k j)
        have : ‖hvec k j‖ ≤ (1 + hsq k) / 2 := by nlinarith [sq_nonneg (‖hvec k j‖ - 1)]
        calc ‖hvec k j‖ ≤ (1 + hsq k) / 2 := this
          _ = (1 + (hsq k)⁻¹) / 2 * hsq k := by field_simp; ring
      calc (hsq k)⁻¹ * ‖star (hvec k) ⬝ᵥ v‖ ≤ (hsq k)⁻¹ * ∑ j, ‖hvec k j‖ * S :=
            mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hpos.le)
        _ ≤ (hsq k)⁻¹ * ∑ _j : Dir, (1 + (hsq k)⁻¹) / 2 * hsq k * S :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hj j) hS) (inv_nonneg.2 hpos.le)
        _ = 2 * S * (1 + (hsq k)⁻¹) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card Dir : ℝ) = 4 := by simp [Dir]
            rw [this]
            field_simp
            ring
    · intro i
      rw [norm_mul, hn]
      have : ‖hvec k i‖ * ((hsq k)⁻¹ * ‖star (hvec k) ⬝ᵥ v‖) ≤ (hsq k)⁻¹ * (4 * S * hsq k) := by
        calc ‖hvec k i‖ * ((hsq k)⁻¹ * ‖star (hvec k) ⬝ᵥ v‖)
            = (hsq k)⁻¹ * (‖hvec k i‖ * ‖star (hvec k) ⬝ᵥ v‖) := by ring
          _ ≤ (hsq k)⁻¹ * (‖hvec k i‖ * ∑ j, ‖hvec k j‖ * S) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
                (inv_nonneg.2 hpos.le)
          _ ≤ (hsq k)⁻¹ * (4 * S * hsq k) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpos.le)
              have : ‖hvec k i‖ * ∑ j, ‖hvec k j‖ * S ≤ ∑ _j : Dir, hsq k * S := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun j _ => ?_
                calc ‖hvec k i‖ * (‖hvec k j‖ * S) = (‖hvec k i‖ * ‖hvec k j‖) * S := by ring
                  _ ≤ hsq k * S := mul_le_mul_of_nonneg_right (Lib.Misc.norm_hvec_mul_le k i j) hS
              refine this.trans (le_of_eq ?_)
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have h4 : (Fintype.card Dir : ℝ) = 4 := by simp [Dir]
              rw [h4]; ring
      refine this.trans (le_of_eq ?_)
      field_simp

theorem norm_piK_apply_le (k : Dir → ℝ) (v : Dir → ℂ) (S : ℝ) (hv : ∀ j, ‖v j‖ ≤ S) (hS : 0 ≤ S)
    (i : Dir) : ‖(piK k *ᵥ v) i‖ ≤ 5 * S := by
  rw [Lib.SUChart.piK_apply]
  refine (norm_sub_le _ _).trans ?_
  have := (norm_gcoef_le k v S hv hS).2 i
  linarith [hv i]

end YMFlow.M1.Lift

end
