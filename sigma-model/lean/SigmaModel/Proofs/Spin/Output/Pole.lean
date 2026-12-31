module

public import SigmaModel.Statements.Spin.Output
import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
import SigmaModel.Proofs.Spin.Cutoff.Rotation

/-!
# Motion of the pole in SpinOutputRegular

Paper 1, L5218. Subtract a common rotation so that the remaining tangent
velocity fixes the pole.
-/

public section

namespace SigmaModel.SpinOutput

open Bg SpinCutoffBounds

/-- Convert a bound for velocities fixing the pole to a bound at every site. -/
theorem site_derivative_le {S : Finset Lattice} {n l : ℕ} {F : (S → Amb n) → Tensor n l}
    (heq : SpinTensorEquivariant F) (q : Config S n) (p y : S)
    (hF : DifferentiableAt ℝ F (ambientConfig q)) {M B : ℝ}
    (hM : ‖F (ambientConfig q)‖ ≤ M)
    (hB : ∀ v : S → Amb n, v p = 0 → ‖v‖ ≤ 1 →
      (∀ z, inner ℝ (q z : Amb n) (v z) = 0) →
      ‖fderiv ℝ F (ambientConfig q) v‖ ≤ B)
    (v : Amb n) (hv : ‖v‖ ≤ 1) (ht : inner ℝ (q y : Amb n) v = 0) :
    ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤
      2 * B + ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * M := by
  classical
  let w : S → Amb n := Pi.single y v
  have hwt (z : S) : inner ℝ (q z : Amb n) (w z) = 0 := by
    by_cases h : z = y
    · subst z
      simpa only [w, Pi.single_eq_same] using ht
    · simp only [w, Pi.single_eq_of_ne h, inner_zero_right]
  let A := spinGenerator (q p : Amb n) (w p)
  obtain ⟨hA, hAp, hAn, -⟩ := HorizontalGenerator.proof n (q p) (w p) (hwt p)
  change SpinSkew A at hA
  change A (q p) = w p at hAp
  change ‖A‖ = ‖w p‖ at hAn
  have hw : ‖w‖ ≤ 1 := by simpa only [w, Pi.norm_single] using hv
  have hA₁ : ‖A‖ ≤ 1 := hAn.le.trans ((norm_le_pi_norm _ p).trans hw)
  let a : S → Amb n := fun z => A (q z)
  let u : S → Amb n := (1 / 2 : ℝ) • (w - a)
  have hat (z : S) : inner ℝ (q z : Amb n) (a z) = 0 := by
    have h := hA (q z) (q z)
    rw [real_inner_comm] at h
    exact (by linarith only [h] : inner ℝ (q z : Amb n) (A (q z)) = 0)
  have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun z =>
    (A.le_opNorm (q z)).trans (by simpa only [a, norm_eq_of_mem_sphere, mul_one] using hA₁)
  have hup : u p = 0 := by
    simp only [u, Pi.smul_apply, Pi.sub_apply, a, hAp, sub_self, smul_zero]
  have hu : ‖u‖ ≤ 1 := by
    change ‖(1 / 2 : ℝ) • (w - a)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have h := (norm_sub_le w a).trans (add_le_add hw ha)
    linarith
  have hut (z : S) : inner ℝ (q z : Amb n) (u z) = 0 := by
    simp only [u, Pi.smul_apply, Pi.sub_apply, real_inner_smul_right, inner_sub_right,
      hwt, hat, sub_self, mul_zero]
  have hwu : w = (2 : ℝ) • u + a := by
    change w = (2 : ℝ) • ((1 / 2 : ℝ) • (w - a)) + a
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, sub_add_cancel]
  change ‖fderiv ℝ F (ambientConfig q) w‖ ≤ _
  nth_rw 1 [hwu]
  rw [map_add, map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hB u hup hu hut) (by norm_num)
  · have hc : 0 ≤ (Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l := by positivity
    refine (common_rotation_le heq hF A hA).trans ?_
    calc
      _ ≤ ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * 1 * ‖F (ambientConfig q)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₁ hc) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hM hc

end SigmaModel.SpinOutput
