module

public import SigmaModel.Proofs.Cost.AngleTensor.HarmonicMatrix
public import SigmaModel.Proofs.Spin.Contraction.OutputWeights

/-!
# Projection of degree-two tests
The matrix and scalar estimates used in CostAngleTensor, L5027–L5032.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

namespace SigmaModel.CostAngleTensor

noncomputable section

/-- The projection to the tangent plane, as a matrix. -/
@[expose] def tangentMatrix {n : ℕ} (e : Sph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - vecMulVec (e : Amb n) (e : Amb n)

private theorem dot_inner {n : ℕ} (u v : Amb n) :
    (u : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem project_apply {n : ℕ} (e : Sph n) (v : Amb n) :
    toEuclideanLin (tangentMatrix e) v = Bg.spinProj (e : Amb n) v := by
  change (WithLp.toLp 2 (tangentMatrix e *ᵥ (v : Fin n → ℝ))) = _
  simp only [tangentMatrix, Bg.spinProj, sub_mulVec, one_mulVec, vecMulVec_mulVec,
    dot_inner, op_smul_eq_smul, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]

theorem project_norm {n : ℕ} (e : Sph n) : ‖tangentMatrix e‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖toEuclideanLin (tangentMatrix e) v‖ ≤ 1 * ‖v‖
  rw [project_apply, one_mul]
  exact SpinContraction.spinProj_norm_le e v

theorem project_pole {n : ℕ} (e : Sph n) :
    tangentMatrix e *ᵥ (e : Amb n) = 0 := by
  simp [tangentMatrix, sub_mulVec, vecMulVec_mulVec, dot_inner]

private theorem project_symm {n : ℕ} (e : Sph n) :
    (tangentMatrix e).transpose = tangentMatrix e := by
  simp [tangentMatrix, transpose_vecMulVec]

theorem project_sq {n : ℕ} (e : Sph n) :
    tangentMatrix e * tangentMatrix e = tangentMatrix e := by
  have h : (e : Amb n) ᵥ* tangentMatrix e = tangentMatrix e *ᵥ (e : Amb n) := by
    rw [← vecMul_transpose, project_symm]
  change (1 - vecMulVec (e : Amb n) (e : Amb n)) * tangentMatrix e = tangentMatrix e
  rw [sub_mul, one_mul, vecMulVec_mul, h, project_pole]
  simp

theorem project_rank_one {n : ℕ} (e : Sph n) (v : Amb n) :
    tangentMatrix e * vecMulVec v v * tangentMatrix e =
      vecMulVec (tangentMatrix e *ᵥ v) (tangentMatrix e *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← project_symm e, vecMul_transpose, project_symm]

private theorem rank_one_norm {n : ℕ} (v : Amb n) : ‖vecMulVec v v‖ ≤ ‖v‖ ^ 2 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro u
  change ‖toEuclideanLin (vecMulVec v v) u‖ ≤ _
  have he : toEuclideanLin (vecMulVec v v) u = inner ℝ v u • v := by
    change WithLp.toLp 2 (vecMulVec v v *ᵥ (u : Fin n → ℝ)) = _
    rw [vecMulVec_mulVec, dot_inner, op_smul_eq_smul, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rw [he, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (‖v‖ * ‖u‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

theorem project_bound {n : ℕ} (e : Sph n) (T : Matrix (Fin n) (Fin n) ℝ) :
    ‖tangentMatrix e * T * tangentMatrix e‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖tangentMatrix e * T‖ * ‖tangentMatrix e‖ := l2_opNorm_mul _ _
    _ ≤ ‖tangentMatrix e‖ * ‖T‖ := by
      refine (mul_le_of_le_one_right (norm_nonneg _) (project_norm e)).trans
        (l2_opNorm_mul _ _)
    _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) (project_norm e)

theorem norm_harmonic_sphere {n : ℕ} (hn : 2 ≤ n) (v : Sph n) :
    ‖harmonic 2 (v : Amb n)‖ = 1 := by
  obtain ⟨P, c, hp⟩ := Bg.Harmonics.proof n 2 hn
  rw [← (Bg.HarmonicDefs.proof n 2 P c hp).2 v]
  exact hp.2.2 v

/-- Bounded linear conversion from Euclidean tensor coordinates to matrices. -/
def tensorMatrixCLM (n : ℕ) : Tensor n 2 →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  tensorMatrix.toContinuousLinearMap

theorem tensorMatrixCLM_apply {n : ℕ} (T : Tensor n 2) :
    tensorMatrixCLM n T = tensorMatrix T := by
  simp only [tensorMatrixCLM, LinearMap.coe_toContinuousLinearMap']

theorem norm_tensorMatrix_le {n : ℕ} (T : Tensor n 2) :
    ‖tensorMatrix T‖ ≤ ‖tensorMatrixCLM n‖ * ‖T‖ := by
  rw [← tensorMatrixCLM_apply]
  exact (tensorMatrixCLM n).le_opNorm T

private theorem harmonic_project_chord {n : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1))
    (e v : Sph n) :
    ‖Bg.spinProj (e : Amb n) (v : Amb n)‖ ≤
      (‖tensorMatrixCLM n‖ / c) *
        ‖harmonic 2 (v : Amb n) - harmonic 2 (e : Amb n)‖ := by
  let T := vecMulVec (v : Amb n) (v : Amb n) - vecMulVec (e : Amb n) (e : Amb n)
  have hT : tensorMatrix (harmonic 2 (v : Amb n) - harmonic 2 (e : Amb n)) = c • T := by
    rw [map_sub, h, h, ← smul_sub]
    congr 1
    dsimp [T]
    abel
  have he : toEuclideanLin (tangentMatrix e * T) (v : Amb n) =
      Bg.spinProj (e : Amb n) (v : Amb n) := by
    rw [← project_apply]
    change WithLp.toLp 2 ((tangentMatrix e * T) *ᵥ (v : Fin n → ℝ)) =
      WithLp.toLp 2 (tangentMatrix e *ᵥ (v : Fin n → ℝ))
    dsimp only [T]
    rw [mul_sub, mul_vecMulVec, mul_vecMulVec, project_pole, zero_vecMulVec, sub_zero,
      vecMulVec_mulVec, dot_inner]
    simp
  have hbound : ‖Bg.spinProj (e : Amb n) (v : Amb n)‖ ≤ ‖T‖ := by
    have hh := l2_opNorm_mulVec (tangentMatrix e * T) (v : Amb n)
    change ‖toEuclideanLin (tangentMatrix e * T) (v : Amb n)‖ ≤ _ at hh
    rw [he, show ‖(v : Amb n)‖ = 1 by simp, mul_one] at hh
    exact hh.trans ((l2_opNorm_mul (tangentMatrix e) T).trans
      (mul_le_of_le_one_left (norm_nonneg T) (project_norm e)))
  have hnorm := norm_tensorMatrix_le (harmonic 2 (v : Amb n) - harmonic 2 (e : Amb n))
  rw [hT, norm_smul, Real.norm_of_nonneg hc.le] at hnorm
  exact hbound.trans (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact hnorm)

/-- A selected harmonic contributes only quadratically in its angular deviation
to the projected second moment. Its radial loss is bounded by the longitudinal
moment at any spin. -/
theorem selected_projection (n : ℕ) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e z v : Sph n) (a : ℝ), 0 ≤ a → a ≤ 1 →
      let G := a • harmonic 2 (v : Amb n)
      ‖tangentMatrix e * tensorMatrix G * tangentMatrix e + (c / n) • tangentMatrix e‖ ≤
        C * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 + |inner ℝ G (harmonic 2 (z : Amb n)) - 1|) := by
  let K := ‖tensorMatrixCLM n‖ / c
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := c * (2 * K ^ 2 + 2 * K ^ 2 + 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro e z v a ha ha1 G
  have hv := norm_harmonic_sphere hn v
  have hz := norm_harmonic_sphere hn z
  have he := norm_harmonic_sphere hn e
  have hG : ‖G‖ = a := by dsimp [G]; rw [norm_smul, Real.norm_of_nonneg ha, hv, mul_one]
  have hrad : 1 - a ≤ |inner ℝ G (harmonic 2 (z : Amb n)) - 1| := by
    have hh := real_inner_le_norm G (harmonic 2 (z : Amb n))
    rw [hG, hz, mul_one] at hh
    exact (by linarith [neg_le_abs (inner ℝ G (harmonic 2 (z : Amb n)) - 1)])
  let p := Bg.spinProj (e : Amb n) (v : Amb n)
  have hp : ‖p‖ ≤ 1 := (SpinContraction.spinProj_norm_le e v).trans_eq (by simp)
  have hch := harmonic_project_chord hc h e v
  have hch' : a * ‖p‖ ≤ K * (‖G - harmonic 2 (e : Amb n)‖ + (1 - a)) := by
    have hsplit : a • (harmonic 2 (v : Amb n) - harmonic 2 (e : Amb n)) =
        (G - harmonic 2 (e : Amb n)) + (1 - a) • harmonic 2 (e : Amb n) := by
      dsimp [G]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hh := norm_add_le (G - harmonic 2 (e : Amb n))
      ((1 - a) • harmonic 2 (e : Amb n))
    rw [← hsplit, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg (sub_nonneg.mpr ha1), he, mul_one] at hh
    exact (mul_le_mul_of_nonneg_left hch ha).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh hK)
  have hquad : a * ‖p‖ ^ 2 ≤
      2 * K ^ 2 * ‖G - harmonic 2 (e : Amb n)‖ ^ 2 + (2 * K ^ 2 + 1) * (1 - a) := by
    have h₁ := (sq_le_sq₀ (by positivity) (by positivity)).mpr hch'
    have h₂ : a * ‖p‖ ^ 2 ≤ (a * ‖p‖) ^ 2 + (1 - a) := by
      have hp' : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
      have hh : a * ‖p‖ ^ 2 ≤ 1 :=
        (mul_le_of_le_one_left (sq_nonneg _) ha1).trans hp'
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hh)]
    have h₃ : (1 - a) ^ 2 ≤ 1 - a := by nlinarith
    calc
      _ ≤ (a * ‖p‖) ^ 2 + (1 - a) := h₂
      _ ≤ _ := by
        nlinarith only [h₁, mul_le_mul_of_nonneg_left h₃ (sq_nonneg K),
          sq_nonneg (K * (‖G - harmonic 2 (e : Amb n)‖ - (1 - a)))]
  have halg : tangentMatrix e * tensorMatrix G * tangentMatrix e +
      (c / n) • tangentMatrix e =
      (a * c) • vecMulVec p p + ((1 - a) * (c / n)) • tangentMatrix e := by
    dsimp only [G]
    rw [map_smul, h, smul_smul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      project_rank_one, mul_smul_comm, mul_one, smul_mul_assoc, project_sq, smul_sub,
      smul_smul]
    have hproj : (tangentMatrix e *ᵥ (v : Amb n)) = (p : Fin n → ℝ) :=
      congrArg WithLp.ofLp (project_apply e v)
    rw [hproj, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    rw [show c / (n : ℝ) - a * c * (n : ℝ)⁻¹ = (1 - a) * (c / n) by ring]
  rw [halg]
  have hc' : c / n ≤ c := div_le_self hc.le (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ a * c * ‖p‖ ^ 2 + ((1 - a) * (c / n)) * 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left (rank_one_norm p) (by positivity))
        (mul_le_mul_of_nonneg_left (project_norm e) (by positivity))
    _ ≤ c * (a * ‖p‖ ^ 2 + (1 - a)) := by
      have := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr ha1)
      nlinarith
    _ ≤ C * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 +
        |inner ℝ G (harmonic 2 (z : Amb n)) - 1|) := by
      dsimp [C]
      have h₁ := mul_le_mul_of_nonneg_left hquad hc.le
      have h₂ := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ c * (2 * K ^ 2 + 2))
      have h₃ := mul_nonneg (by positivity : 0 ≤ c * (2 * K ^ 2 + 2))
        (sq_nonneg ‖G - harmonic 2 (e : Amb n)‖)
      have h₄ := mul_nonneg (by positivity : 0 ≤ c * 2 * K ^ 2)
        (abs_nonneg (inner ℝ G (harmonic 2 (z : Amb n)) - 1))
      nlinarith only [h₁, h₂, h₃, h₄]

end

end SigmaModel.CostAngleTensor

