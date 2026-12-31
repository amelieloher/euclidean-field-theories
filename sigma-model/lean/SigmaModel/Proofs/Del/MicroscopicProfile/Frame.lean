module

public import SigmaModel.Defs.Del.Insertion
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Frame isometry for DelMicroscopicProfileEnergy
P2:L3898–3906, L3960–3976. The oriented phase frame preserves the lengths of profile chords.
-/

public section

namespace SigmaModel.DelMicroscopicProfileEnergy

open Del
open scoped Matrix

noncomputable section

private def cross (v w : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))

private theorem inner_eq_dot (v w : Amb 3) :
    inner ℝ v w = WithLp.ofLp v ⬝ᵥ WithLp.ofLp w := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

private theorem cross_orthogonal (v w : Amb 3) :
    inner ℝ v (cross v w) = 0 ∧ inner ℝ w (cross v w) = 0 := by
  simp only [inner_eq_dot, cross, dot_self_cross, dot_cross_self, and_self]

private theorem cross_norm_sq (v w : Amb 3) :
    ‖cross v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq_dot, cross,
    cross_dot_cross]
  rw [dotProduct_comm (WithLp.ofLp w) (WithLp.ofLp v), pow_two]

private theorem phase_properties (b a : Sph 3) (hba : inner ℝ (b : Amb 3) (a : Amb 3) = 0)
    (v : Sph 2) :
    let u := (v.val 0) • (a : Amb 3) + (v.val 1) • cross (b : Amb 3) (a : Amb 3)
    ‖u‖ = 1 ∧ inner ℝ (b : Amb 3) u = 0 := by
  have hc : ‖cross (b : Amb 3) (a : Amb 3)‖ ^ 2 = 1 := by
    rw [cross_norm_sq, hba]
    simp
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 = 1 := by
    have hv' : ‖(v : Amb 2)‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hv'
    simpa only [Real.norm_eq_abs, sq_abs] using hv'
  intro u
  have hb₀ := (cross_orthogonal (b : Amb 3) (a : Amb 3)).1
  have ha₀ := (cross_orthogonal (b : Amb 3) (a : Amb 3)).2
  have hu : ‖u‖ ^ 2 = 1 := by
    dsimp only [u]
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self]
    simpa only [real_inner_smul_left, real_inner_smul_right, ha₀, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_eq_of_mem_sphere, SetLike.coe_mem, norm_zero, zero_add, one_pow, mul_one, hc]
      using hv
  exact ⟨(sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by simpa using hu), by
    simp only [u, inner_add_right, real_inner_smul_right, hb₀, hba, mul_zero, add_zero]⟩

private theorem orthonormal_cross {b u : Amb 3} (hb : ‖b‖ = 1) (hu : ‖u‖ = 1)
    (hbu : inner ℝ b u = 0) {ε : ℝ} (hε : |ε| = 1) :
    Orthonormal ℝ (![u, ε • cross b u, b] : Fin 3 → Amb 3) := by
  have hnorm : ‖cross b u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [cross_norm_sq, hb, hu, hbu]
  have ⟨hbc, huc⟩ := cross_orthogonal b u
  have hcb := (real_inner_comm b (cross b u)).trans hbc
  have hcu := (real_inner_comm u (cross b u)).trans huc
  have hub := (real_inner_comm b u).trans hbu
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [real_inner_smul_left, real_inner_smul_right,
      hbu, hub, hbc, hcb, huc, hcu, hb, hu, hnorm, norm_smul, Real.norm_eq_abs, hε]

private def frameIsometry (w : Fin 3 → Amb 3) (hw : Orthonormal ℝ w) :
    Amb 3 →ₗᵢ[ℝ] Amb 3 where
  toFun x := ∑ i, x i • w i
  map_add' x y := by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  norm_map' x := by
    change ‖∑ i, x i • w i‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq (∑ i, x i • w i), hw.inner_sum,
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, pow_two]

/-- The phase and sign act by a linear isometry when the reference direction is tangent. -/
def profileIsometry {frame : Sph 3 → Sph 3} (b : Sph 3)
    (hb : inner ℝ (frame b : Amb 3) (b : Amb 3) = 0) (phase : Sph 2) (sign : Fin 2) :
    Amb 3 →ₗᵢ[ℝ] Amb 3 := by
  let u := frameVector frame b phase
  let ε : ℝ := if sign = 0 then 1 else -1
  have hε : |ε| = 1 := by simp [ε, apply_ite]
  obtain ⟨hu, hbu⟩ := phase_properties b (frame b) ((real_inner_comm _ _).trans hb) phase
  exact frameIsometry ![u, ε • cross (b : Amb 3) u, (b : Amb 3)]
    (orthonormal_cross (by simp) hu hbu hε)

theorem profileIsometry_apply {frame : Sph 3 → Sph 3} (b : Sph 3)
    (hb : inner ℝ (frame b : Amb 3) (b : Amb 3) = 0) (phase : Sph 2) (sign : Fin 2)
    (ψ : ℝ → ℝ) (r t : ℝ) (z : E2) :
    profileIsometry b hb phase sign
      (insertionProfile ψ r t (ContinuousLinearEquiv.refl ℝ E2) z) =
      profileAt ψ r t frame b phase sign z := by
  simp [profileIsometry, frameIsometry, profileAt, Fin.sum_univ_three, cross]

theorem profileIsometry_pole {frame : Sph 3 → Sph 3} (b : Sph 3)
    (hb : inner ℝ (frame b : Amb 3) (b : Amb 3) = 0) (phase : Sph 2) (sign : Fin 2) :
    profileIsometry b hb phase sign (EuclideanSpace.single 2 1) = (b : Amb 3) := by
  simp [profileIsometry, frameIsometry, Fin.sum_univ_three]

end
end SigmaModel.DelMicroscopicProfileEnergy
