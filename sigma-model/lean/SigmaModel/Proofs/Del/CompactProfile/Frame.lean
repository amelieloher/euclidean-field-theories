module

public import SigmaModel.Defs.Del.Insertion

/-!
# Frame identities for DelCompactProfileEnergy
P2:L3978–3986. The base, phase and sign act by a linear isometry.
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Del Compact
open scoped Matrix

noncomputable section

private def cross (v w : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))

private theorem inner_eq_dot (v w : Amb 3) :
    inner ℝ v w = WithLp.ofLp v ⬝ᵥ WithLp.ofLp w := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

private theorem inner_cross_left (v w : Amb 3) : inner ℝ v (cross v w) = 0 := by
  rw [inner_eq_dot]
  exact dot_self_cross _ _

private theorem inner_cross_right (v w : Amb 3) : inner ℝ w (cross v w) = 0 := by
  rw [inner_eq_dot]
  exact dot_cross_self _ _

private theorem cross_norm_sq (v w : Amb 3) :
    ‖cross v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq w,
    ← real_inner_self_eq_norm_sq (cross v w)]
  rw [inner_eq_dot, cross, WithLp.ofLp_toLp, cross_dot_cross]
  rw [← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, real_inner_comm w v, pow_two]

private theorem phase_norm_orthogonal {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (phase : Sph 2) :
    ‖frameVector frame b phase‖ ^ 2 = 1 ∧
      inner ℝ (b : Amb 3) (frameVector frame b phase) = 0 := by
  have hb : ‖(b : Amb 3)‖ = 1 := by simp
  have hf' : ‖(frame b : Amb 3)‖ = 1 := by simp
  have hbf : inner ℝ (b : Amb 3) (frame b : Amb 3) = 0 := by
    rw [real_inner_comm]
    exact hf.2 b
  have hc : ‖cross (b : Amb 3) (frame b : Amb 3)‖ ^ 2 = 1 := by
    rw [cross_norm_sq, hb, hf', hbf]
    norm_num
  have hphase : (phase : Amb 2) 0 ^ 2 + (phase : Amb 2) 1 ^ 2 = 1 := by
    have hn : ‖(phase : Amb 2)‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [Real.norm_eq_abs, sq_abs] using hn
  change ‖(phase : Amb 2) 0 • (frame b : Amb 3) +
    (phase : Amb 2) 1 • cross (b : Amb 3) (frame b : Amb 3)‖ ^ 2 = 1 ∧
    inner ℝ (b : Amb 3) ((phase : Amb 2) 0 • (frame b : Amb 3) +
      (phase : Amb 2) 1 • cross (b : Amb 3) (frame b : Amb 3)) = 0
  constructor
  · rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_cross_right, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hc, hf', mul_one]
    exact hphase
  · simp [inner_add_right, real_inner_smul_right, hbf, inner_cross_left]

private def frameLinear (frame : Sph 3 → Sph 3) (b : Sph 3) (phase : Sph 2)
    (sign : Fin 2) : Amb 3 →ₗ[ℝ] Amb 3 where
  toFun w :=
    w 0 • frameVector frame b phase +
      ((if sign = 0 then 1 else -1) * w 1) • cross (b : Amb 3) (frameVector frame b phase) +
      w 2 • (b : Amb 3)
  map_add' v w := by
    simp only [PiLp.add_apply, mul_add, add_smul]
    abel
  map_smul' s w := by
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
    rw [mul_left_comm (if sign = 0 then (1 : ℝ) else -1)]

private theorem frameLinear_norm {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (phase : Sph 2) (sign : Fin 2) (w : Amb 3) :
    ‖frameLinear frame b phase sign w‖ = ‖w‖ := by
  let a := frameVector frame b phase
  let c := cross (b : Amb 3) a
  have hb : ‖(b : Amb 3)‖ = 1 := by simp
  have ⟨ha, hba⟩ := phase_norm_orthogonal hf b phase
  change ‖a‖ ^ 2 = 1 at ha
  change inner ℝ (b : Amb 3) a = 0 at hba
  have hc : ‖c‖ ^ 2 = 1 := by
    rw [cross_norm_sq, ha, hb, hba]
    norm_num
  have hab : inner ℝ a (b : Amb 3) = 0 := (real_inner_comm _ _).trans hba
  have hcb : inner ℝ c (b : Amb 3) = 0 := (real_inner_comm _ _).trans (inner_cross_left _ _)
  have hac : inner ℝ a c = 0 := inner_cross_right _ _
  let s : ℝ := if sign = 0 then 1 else -1
  have hs : s ^ 2 = 1 := by dsimp [s]; split <;> norm_num
  have hsq : ‖frameLinear frame b phase sign w‖ ^ 2 = ‖w‖ ^ 2 := by
    change ‖w 0 • a + (s * w 1) • c + w 2 • (b : Amb 3)‖ ^ 2 = ‖w‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_add_add_self]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hac, hab, hcb,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hb, ha, hc,
      mul_one, mul_zero, add_zero]
    rw [EuclideanSpace.norm_sq_eq w, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hs, one_mul]
  nlinarith only [hsq, norm_nonneg (frameLinear frame b phase sign w), norm_nonneg w]

def profileFrame {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (phase : Sph 2) (sign : Fin 2) : Amb 3 →ₗᵢ[ℝ] Amb 3 :=
  ⟨frameLinear frame b phase sign, frameLinear_norm hf b phase sign⟩

theorem profileFrame_apply {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (phase : Sph 2) (sign : Fin 2) (ψ : ℝ → ℝ) (radius t : ℝ) (z : E2) :
    profileFrame hf b phase sign
      (insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z) =
      profileAt ψ radius t frame b phase sign z := by rfl

theorem profileFrame_pole {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (phase : Sph 2) (sign : Fin 2) :
    profileFrame hf b phase sign (EuclideanSpace.single 2 1) = (b : Amb 3) := by
  change (EuclideanSpace.single 2 (1 : ℝ) : Amb 3) 0 • frameVector frame b phase +
    ((if sign = 0 then (1 : ℝ) else -1) * (EuclideanSpace.single 2 (1 : ℝ) : Amb 3) 1) •
      cross (b : Amb 3) (frameVector frame b phase) +
    (EuclideanSpace.single 2 (1 : ℝ) : Amb 3) 2 • (b : Amb 3) = _
  simp

end
end SigmaModel.DelCompactProfileEnergy

