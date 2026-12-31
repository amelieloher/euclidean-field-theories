module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Energy estimate for the inhomogeneous variational equation of the box flow. -/

open Set InnerProductSpace
open scoped InnerProductSpace Topology

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Energy estimate for the inhomogeneous variational equations at paper line 4493. -/
public theorem forced_variation_norm_sq {d d' : ℝ → E} {T K M : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt d (d' s) (Icc 0 T) s)
    (he : ∀ s ∈ Ioo 0 T, ⟪d s, d' s⟫_ℝ ≤ K * ‖d s‖ ^ 2 + M * ‖d s‖) :
    ‖d T‖ ^ 2 ≤ Real.exp ((2 * K + 1) * T) * (‖d 0‖ ^ 2 + T * M ^ 2) := by
  let a := 2 * K + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F (s : ℝ) := Real.exp (-a * s) * ‖d s‖ ^ 2 - s * M ^ 2
  have hdc : ContinuousOn d (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hc : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hdc.norm.pow 2)).sub (continuous_id.mul continuous_const).continuousOn
  have hD (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt F (Real.exp (-a * s) * (2 * ⟪d s, d' s⟫_ℝ - a * ‖d s‖ ^ 2) - M ^ 2) s := by
    have hl := ((hasDerivAt_id s).const_mul (-a)).exp
    have hr := ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).norm_sq
    have h := (hl.mul hr).sub ((hasDerivAt_id s).mul_const (M ^ 2))
    simp only [id_eq, mul_one, one_mul] at h
    convert h using 1
    ring
  have hm : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      have h := he s hs
      have h₁ : 2 * ⟪d s, d' s⟫_ℝ - a * ‖d s‖ ^ 2 ≤ M ^ 2 := by
        dsimp [a]
        nlinarith only [h, sq_nonneg (M - ‖d s‖)]
      have h₂ : Real.exp (-a * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1.le)
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₂ (sq_nonneg M)))
  have hb : Real.exp (-a * T) * ‖d T‖ ^ 2 ≤ ‖d 0‖ ^ 2 + T * M ^ 2 := by
    have h := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    simp only [F, mul_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at h
    exact sub_le_iff_le_add.mp h
  have h := mul_le_mul_of_nonneg_left hb (Real.exp_pos (a * T)).le
  have hProd : Real.exp (a * T) * Real.exp (-a * T) = 1 := by
    rw [← Real.exp_add, show a * T + -a * T = 0 by ring, Real.exp_zero]
  rwa [← mul_assoc, hProd, one_mul] at h

end Phi44.Proofs.Generator
