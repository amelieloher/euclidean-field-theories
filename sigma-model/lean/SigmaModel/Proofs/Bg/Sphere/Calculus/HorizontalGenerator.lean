module

public import SigmaModel.Statements.Bg.Sphere.Calculus

/-!
# HorizontalGenerator

L594–L596 identifies the horizontal lift and its norm.
The discarded endomorphism kills the spin and is Hilbert–Schmidt orthogonal to the lift.
-/

public section

namespace SigmaModel.Bg
namespace HorizontalGenerator

private noncomputable abbrev axis {n : ℕ} (i : Fin n) : Amb n :=
  EuclideanSpace.single i 1

private theorem generator_apply {n : ℕ} (e v u : Amb n) :
    spinGenerator e v u = inner ℝ e u • v - inner ℝ v u • e := by
  simp [spinGenerator]

private theorem generator_skew {n : ℕ} (e v : Amb n) : SpinSkew (spinGenerator e v) := by
  intro u w
  simp only [generator_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u e, real_inner_comm u v]
  ring

private theorem generator_apply_spin {n : ℕ} (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) : spinGenerator q v q = v := by
  rw [generator_apply, real_inner_comm (q : Amb n) v, hv,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  simp

private theorem generator_norm_sq {n : ℕ} (q : Sph n) (v u : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) :
    ‖spinGenerator q v u‖ ^ 2 = inner ℝ (q : Amb n) u ^ 2 * ‖v‖ ^ 2 + inner ℝ v u ^ 2 := by
  rw [generator_apply, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (q : Amb n) v, hv]
  simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem generator_norm {n : ℕ} (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) : ‖spinGenerator q v‖ = ‖v‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    have hproj : ‖spinProj q u‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ (q : Amb n) u ^ 2 := by
      rw [spinProj, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (q : Amb n) u]
      simp [norm_smul, Real.norm_eq_abs, sq_abs]
      ring
    have hinner : inner ℝ v (spinProj q u) = inner ℝ v u := by
      rw [spinProj, inner_sub_right, real_inner_smul_right, real_inner_comm (q : Amb n) v, hv]
      simp
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (abs_real_inner_le_norm v (spinProj q u))
    rw [sq_abs, mul_pow, hinner, hproj] at h
    rw [generator_norm_sq q v u hv, mul_pow]
    linarith only [h]
  · have h := (spinGenerator (q : Amb n) v).le_opNorm (q : Amb n)
    simpa only [generator_apply_spin q v hv, norm_eq_of_mem_sphere, mul_one] using h

private theorem generator_column_energy {n : ℕ} (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) :
    (∑ i, ‖spinGenerator q v (axis i)‖ ^ 2) = 2 * ‖v‖ ^ 2 := by
  simp_rw [generator_norm_sq q v _ hv, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcoords (w : Amb n) : (∑ i, inner ℝ w (axis i) ^ 2) = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [axis, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
  rw [hcoords, hcoords, norm_eq_of_mem_sphere, one_pow, one_mul, two_mul]

private theorem sum_coord_inner {n : ℕ} (C : Amb n →L[ℝ] Amb n) (u v : Amb n) :
    (∑ i, u i * inner ℝ v (C (axis i))) = inner ℝ v (C u) := by
  have hu : (∑ i, u i • axis i) = u := by
    ext j
    simp [axis, Pi.single_apply]
  calc
    _ = inner ℝ v (C (∑ i, u i • axis i)) := by
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = _ := by rw [hu]

private theorem generator_column_cross {n : ℕ} (q : Sph n) (v : Amb n)
    (C : Amb n →L[ℝ] Amb n) (hC : SpinSkew C) (hz : C q = 0) :
    (∑ i, inner ℝ (spinGenerator q v (axis i)) (C (axis i))) = 0 := by
  have hqv : inner ℝ (q : Amb n) (C v) = 0 := by
    calc
      _ = inner ℝ (C v) (q : Amb n) := real_inner_comm _ _
      _ = -inner ℝ v (C q) := hC v q
      _ = 0 := by rw [hz, inner_zero_right, neg_zero]
  have haxis (u : Amb n) (i : Fin n) : inner ℝ u (axis i) = u i := by
    simp [axis, EuclideanSpace.inner_single_right]
  simp only [generator_apply, inner_sub_left, real_inner_smul_left, haxis,
    Finset.sum_sub_distrib, sum_coord_inner, hz, inner_zero_right, hqv, sub_zero]

end HorizontalGenerator

theorem HorizontalGenerator.proof : HorizontalGenerator.Stmt := by
  intro n q v hv
  let A := spinGenerator (q : Amb n) v
  have hA : SpinSkew A := generator_skew _ _
  have hAq : A q = v := generator_apply_spin q v hv
  have hcols : (∑ i, ‖A (axis i)‖ ^ 2) = 2 * ‖v‖ ^ 2 := generator_column_energy q v hv
  refine ⟨hA, hAq, generator_norm q v hv, hcols, ?_⟩
  intro B hB hBq
  let C := B - A
  have hC : SpinSkew C := by
    intro u w
    simp only [C, sub_apply, inner_sub_left, inner_sub_right, hB u w, hA u w]
    ring
  have hz : C q = 0 := by simp [C, hBq, hAq]
  have hBA (i : Fin n) : B (axis i) = A (axis i) + C (axis i) := by
    rw [show C (axis i) = B (axis i) - A (axis i) from rfl]
    abel
  change (∑ i, ‖B (axis i)‖ ^ 2) = 2 * ‖v‖ ^ 2 + ∑ i, ‖C (axis i)‖ ^ 2
  calc
    _ = ∑ i, ‖A (axis i) + C (axis i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => congrArg (fun w : Amb n => ‖w‖ ^ 2) (hBA i)
    _ = _ := by
      simp_rw [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hcols, show (∑ i, inner ℝ (A (axis i)) (C (axis i))) = 0 from
        generator_column_cross q v C hC hz, mul_zero, add_zero]

end SigmaModel.Bg
