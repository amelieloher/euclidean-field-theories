module

public import SigmaModel.Statements.Bg.Sphere.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Quaternion logarithms

`QuaternionArc.proof` supplies the fixed relative logarithms and the unit arcs
in Paper 1, L6149–6155.
-/

public section

namespace SigmaModel.Bg

open NormedSpace

private theorem exp_pure_smul_of_pos (b : Quaternion ℝ) (hb : b.re = 0)
    (hunit : ‖b‖ = 1) {θ : ℝ} (hθ : 0 < θ) :
    exp (θ • b) = (Real.cos θ : Quaternion ℝ) + Real.sin θ • b := by
  have hnorm : ‖θ • b‖ = θ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.le, hunit, mul_one]
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hb]), hnorm,
    smul_smul, div_mul_cancel₀ _ hθ.ne']

private theorem imaginary_norm_sq (a : Quaternion ℝ) (ha : ‖a‖ = 1) :
    ‖a.im‖ ^ 2 = 1 - a.re ^ 2 := by
  have h : Quaternion.normSq a = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, ha, mul_one]
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [Quaternion.normSq_def'] at h
  simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  linarith

private theorem exp_imaginary_direction (a : Quaternion ℝ) (ha : ‖a‖ = 1)
    (him : a.im ≠ 0) : ∃ u : Quaternion ℝ, u.re = 0 ∧ exp u = a := by
  have hnorm : 0 < ‖a.im‖ := norm_pos_iff.mpr him
  have hsq := imaginary_norm_sq a ha
  have hre : |a.re| < 1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    nlinarith [sq_pos_of_pos hnorm]
  let b : Quaternion ℝ := ‖a.im‖⁻¹ • a.im
  have hb : b.re = 0 := by simp [b]
  have hunit : ‖b‖ = 1 := by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne']
  have hsin : Real.sin (Real.arccos a.re) = ‖a.im‖ := by
    rw [Real.sin_arccos, ← hsq, Real.sqrt_sq hnorm.le]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hre
  refine ⟨Real.arccos a.re • b, by simp [hb], ?_⟩
  rw [exp_pure_smul_of_pos b hb hunit (Real.arccos_pos.mpr hhi),
    Real.cos_arccos hlo.le hhi.le, hsin]
  dsimp only [b]
  rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul, Quaternion.re_add_im]

/-- The pure quaternion on the third axis has unit length. -/
theorem Quaternion.halfTurnLift_norm : ‖halfTurnLift‖ = 1 := by
  have hsq : ‖halfTurnLift‖ ^ 2 = 1 ^ 2 := by
    rw [pow_two ‖halfTurnLift‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [halfTurnLift]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem exp_antipode : ∃ u : Quaternion ℝ, u.re = 0 ∧ exp u = -1 := by
  refine ⟨Real.pi • halfTurnLift, by simp [halfTurnLift], ?_⟩
  rw [exp_pure_smul_of_pos halfTurnLift rfl Quaternion.halfTurnLift_norm Real.pi_pos]
  simp

theorem QuaternionArc.proof : QuaternionArc.Stmt := by
  intro a ha
  by_cases ha1 : a = 1
  · subst a
    refine ⟨0, rfl, fun _ => rfl, exp_zero, ?_⟩
    intro t
    simp
  have hlog : ∃ u : Quaternion ℝ, u.re = 0 ∧ exp u = a := by
    by_cases him : a.im = 0
    · have hs := imaginary_norm_sq a ha
      rw [him, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hs
      have hreal : a.re ^ 2 = (1 : ℝ) ^ 2 := by linarith
      have hrepr : a = (a.re : Quaternion ℝ) := by
        simpa [him] using (Quaternion.re_add_im a).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hreal with h | h
      · exact (ha1 (by simpa [h] using hrepr)).elim
      · have haneg : a = -1 := by simpa [h] using hrepr
        rw [haneg]
        exact exp_antipode
    · exact exp_imaginary_direction a ha him
  obtain ⟨u, hu, hexp⟩ := hlog
  refine ⟨u, hu, fun h => (ha1 h).elim, hexp, ?_⟩
  intro t
  simp [hu]

end SigmaModel.Bg
