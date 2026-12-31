module

public import SigmaModel.Defs.Loc.Chords

/-! Tangential readout of full chords for the recurrence (L3040, L3095–L3098). -/

public section

namespace SigmaModel.LocChordWindow

open Bg

theorem spinNorm {n : ℕ} (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using q.property

theorem proj_tangent {n : ℕ} (e : Sph n) (v : Amb n) :
    inner ℝ (e : Amb n) (spinProj e v) = 0 := by
  simp [spinProj, inner_sub_right, real_inner_smul_right]

theorem proj_norm_sq {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖spinProj e v‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ (e : Amb n) v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [spinProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  have he : inner ℝ (e : Amb n) e = 1 := by simp
  rw [he, real_inner_comm v (e : Amb n)]
  ring

theorem proj_norm {n : ℕ} (e : Sph n) (v : Amb n) : ‖spinProj e v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [proj_norm_sq]
  linarith only [sq_nonneg (inner ℝ (e : Amb n) v)]

theorem proj_sub {n : ℕ} (e : Sph n) (v w : Amb n) :
    spinProj e (v - w) = spinProj e v - spinProj e w := by
  simp only [spinProj, inner_sub_right, sub_smul]
  abel

theorem proj_self {n : ℕ} (e : Sph n) : spinProj e (e : Amb n) = 0 := by
  simp [spinProj]

theorem chordWithProjection {n : ℕ} (e q r : Sph n) (b : ℝ) :
    Real.sqrt b * ‖(q : Amb n) - r‖ ≤
      ‖Real.sqrt b • spinProj e (q : Amb n) - Real.sqrt b • spinProj e (r : Amb n)‖ +
      Real.sqrt b * (|1 - inner ℝ (e : Amb n) q| + |1 - inner ℝ (e : Amb n) r|) := by
  let ξ := fun x : Sph n => inner ℝ (e : Amb n) (x : Amb n)
  let z := spinProj e (q : Amb n) - spinProj e (r : Amb n)
  have hd : (q : Amb n) - r = z + (ξ q - ξ r) • (e : Amb n) := by
    simp only [z, spinProj, ξ, sub_smul]
    abel
  have h := norm_add_le z ((ξ q - ξ r) • (e : Amb n))
  rw [← hd, norm_smul, spinNorm, mul_one, Real.norm_eq_abs] at h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he : |ξ q - ξ r| ≤ |1 - ξ q| + |1 - ξ r| := by
    rw [show ξ q - ξ r = -(1 - ξ q) + (1 - ξ r) by ring]
    simpa only [abs_neg] using abs_add_le (-(1 - ξ q)) (1 - ξ r)
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (by rw [mul_add]; gcongr)

theorem heightError {n : ℕ} (e q : Sph n) {b M : ℝ} (hb : 0 < b)
    (hξ : 0 ≤ inner ℝ (e : Amb n) q) (hM : ‖Real.sqrt b • spinProj e (q : Amb n)‖ ≤ M) :
    Real.sqrt b * |1 - inner ℝ (e : Amb n) q| ≤ M ^ 2 / Real.sqrt b := by
  have hu : inner ℝ (e : Amb n) q ≤ 1 := by
    have h := abs_real_inner_le_norm (e : Amb n) (q : Amb n)
    rw [spinNorm, spinNorm, one_mul] at h
    exact (le_abs_self _).trans h
  rw [abs_of_nonneg (sub_nonneg.mpr hu), le_div_iff₀ (Real.sqrt_pos.mpr hb), mul_right_comm,
    ← pow_two, Real.sq_sqrt hb.le]
  have h := pow_le_pow_left₀ (norm_nonneg _) hM 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hb.le, proj_norm_sq, spinNorm, one_pow] at h
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hξ (sub_nonneg.mpr hu)]) hb.le

theorem spanProjectedBasis {n : ℕ} (e : Sph n) (z : Amb n)
    (hz : inner ℝ (e : Amb n) z = 0) :
    ‖z‖ ≤ ∑ j : Fin n, |inner ℝ (spinProj e (EuclideanSpace.single j 1)) z| := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have h (j : Fin n) : inner ℝ (spinProj e (EuclideanSpace.single j 1)) z =
      (B.repr z).ofLp j := by
    simp [spinProj, inner_sub_left, real_inner_smul_left, hz, B, EuclideanSpace.inner_single_left]
  simp only [h]
  calc
    ‖z‖ = ‖∑ j, (B.repr z).ofLp j • B j‖ := congrArg norm (B.sum_repr z).symm
    _ ≤ ∑ j, ‖(B.repr z).ofLp j • B j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, Real.norm_eq_abs, B.orthonormal.norm_eq_one]

end SigmaModel.LocChordWindow
