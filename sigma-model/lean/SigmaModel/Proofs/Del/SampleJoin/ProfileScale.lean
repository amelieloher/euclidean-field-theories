module

public import SigmaModel.Defs.Del.Refinement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The profile at its own mesh for DelSampleJoin

At lattice scale t the rescaled template is a fixed positive-scale smooth
profile with mesh 1/t, P2:L4509–4514.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

theorem insertionProfile_rescale (ψ : ℝ → ℝ) {D t : ℝ} (ht : 0 < t)
    (A : E2 ≃L[ℝ] E2) (x : E2) :
    insertionProfile ψ (D * t) t A x =
      insertionProfile ψ D 1 A (t⁻¹ • x) := by
  have hnorm : ‖t⁻¹ • x‖ = t⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have harg : ‖t⁻¹ • x‖ / D = ‖x‖ / (D * t) := by
    rw [hnorm, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  let w := ψ (‖x‖ / (D * t))
  let a := ‖A x‖ ^ 2 + (t * w) ^ 2
  have hn : ‖A (t⁻¹ • x)‖ ^ 2 + (1 * w) ^ 2 = t⁻¹ ^ 2 * a := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    dsimp [a]
    field_simp
  have htop : 2 * (1 * w) * (t⁻¹ * (A x) 0) = t⁻¹ ^ 2 * (2 * (t * w) * (A x) 0) := by
    field_simp
  have htop' : -2 * (1 * w) * (t⁻¹ * (A x) 1) = t⁻¹ ^ 2 * (-2 * (t * w) * (A x) 1) := by
    field_simp
  have hbottom : ‖A (t⁻¹ • x)‖ ^ 2 - (1 * w) ^ 2 =
      t⁻¹ ^ 2 * (‖A x‖ ^ 2 - (t * w) ^ 2) := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    field_simp
  ext i
  fin_cases i <;> simp only [insertionProfile, harg, PiLp.toLp_apply]
  · change 2 * (t * w) * (A x) 0 / a =
      2 * (1 * w) * (A (t⁻¹ • x)) 0 / (‖A (t⁻¹ • x)‖ ^ 2 + (1 * w) ^ 2)
    rw [hn, map_smul, PiLp.smul_apply, smul_eq_mul, htop]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ht.ne'))).symm
  · change -2 * (t * w) * (A x) 1 / a =
      -2 * (1 * w) * (A (t⁻¹ • x)) 1 / (‖A (t⁻¹ • x)‖ ^ 2 + (1 * w) ^ 2)
    rw [hn, map_smul, PiLp.smul_apply, smul_eq_mul, htop']
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ht.ne'))).symm
  · change (‖A x‖ ^ 2 - (t * w) ^ 2) / a =
      (‖A (t⁻¹ • x)‖ ^ 2 - (1 * w) ^ 2) / (‖A (t⁻¹ • x)‖ ^ 2 + (1 * w) ^ 2)
    rw [hn, hbottom]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ht.ne'))).symm

theorem faceOffset_eq_nodePoint_add {R : ℕ} [NeZero R] (h : ℝ) (p x : Site R R) :
    h • faceOffset p x = nodePoint h p x + h • faceSite (0, 0) := by
  ext i
  fin_cases i <;> simp [faceOffset, nodePoint, faceSite] <;> ring

end SigmaModel.DelSampleJoin
