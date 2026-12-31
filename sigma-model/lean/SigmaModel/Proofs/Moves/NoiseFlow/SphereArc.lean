module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Smooth unit-sphere arcs and the chord bound
P2:L1760, L5668. The arc has constant speed even for antipodal endpoints.
-/

public section

open InnerProductGeometry
open scoped RealInnerProductSpace

namespace SigmaModel.CompactMoveLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit sphere the angle is at most π/2 times the chord. -/
theorem angle_le_pi_div_two_mul_chord {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angle u v ≤ (Real.pi / 2) * ‖u - v‖ := by
  let θ := angle u v
  have hθ : 0 ≤ θ := angle_nonneg _ _
  have hπ : θ ≤ Real.pi := angle_le_pi _ _
  have hi : ⟪u, v⟫ = Real.cos θ := by rw [cos_angle, hu, hv, mul_one, div_one]
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (θ / 2) = θ by ring]
  have hchord : ‖u - v‖ = 2 * Real.sin (θ / 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, hu, hv, hi, hcos]
    ring
  have hj : θ / Real.pi ≤ Real.sin (θ / 2) := by
    convert Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith) using 1
    ring
  change θ ≤ _
  rw [hchord]
  nlinarith only [(div_le_iff₀ Real.pi_pos).mp hj]

private theorem exists_frame {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (hperp : v = -u → ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
      Real.cos (angle u v) • u + Real.sin (angle u v) • w = v := by
  let θ := angle u v
  let z := v - Real.cos θ • u
  have hi : ⟪u, v⟫ = Real.cos θ := by rw [cos_angle, hu, hv, mul_one, div_one]
  have hz : ⟪u, z⟫ = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hi, hu]
  have hzn : ‖z‖ = Real.sin θ := by
    apply (sq_eq_sq₀ (norm_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _))).mp
    rw [show z = v - Real.cos θ • u from rfl, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm u v, hi, hv, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  by_cases h : ‖z‖ = 0
  · have hz' : v = Real.cos θ • u := sub_eq_zero.mp (norm_eq_zero.mp h)
    have hs : Real.sin θ = 0 := hzn.symm.trans h
    have hneg : Real.cos θ = -1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hpos | hneg
      · exact (hne (by simpa [hpos] using hz'.symm)).elim
      · exact hneg
    have hv' : v = -u := by simpa [hneg] using hz'
    obtain ⟨w, hw, huw⟩ := hperp hv'
    refine ⟨w, hw, huw, ?_⟩
    change Real.cos θ • u + Real.sin θ • w = v
    simpa [hneg, hs] using hv'.symm
  · refine ⟨‖z‖⁻¹ • z, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ h]
    · rw [real_inner_smul_right, hz, mul_zero]
    · change Real.cos θ • u + Real.sin θ • (‖z‖⁻¹ • z) = v
      rw [← hzn, smul_smul, mul_inv_cancel₀ h, one_smul]
      exact add_sub_cancel _ _

private theorem norm_frame_sq {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪u, w⟫ = 0) (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho]
  simp [norm_smul, hu, hw, Real.norm_eq_abs, sq_abs]

/-- Two unit vectors admit a great-circle arc on the unit time interval, with a
derivative of norm equal to their angle. For antipodal endpoints, the arc uses
a unit vector orthogonal to the endpoints. -/
theorem exists_smooth_unit_arc {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hperp : v = -u → ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0) :
    ∃ p p' : ℝ → E, p 0 = u ∧ p 1 = v ∧
      ∀ t, ‖p t‖ = 1 ∧ HasDerivAt p (p' t) t ∧ ‖p' t‖ = angle u v := by
  by_cases h : u = v
  · subst v
    have hu' : u ≠ 0 := by
      intro he
      simp [he] at hu
    exact ⟨fun _ => u, fun _ => 0, rfl, rfl, fun t =>
      ⟨hu, hasDerivAt_const t u, by rw [angle_self hu', norm_zero]⟩⟩
  obtain ⟨w, hw, ho, hre⟩ := exists_frame hu hv h hperp
  let θ := angle u v
  let p (t : ℝ) := Real.cos (θ * t) • u + Real.sin (θ * t) • w
  let p' (t : ℝ) := (-Real.sin (θ * t) * θ) • u + (Real.cos (θ * t) * θ) • w
  refine ⟨p, p', by simp [p], by simpa [p, θ] using hre, ?_⟩
  intro t
  have htrig := Real.sin_sq_add_cos_sq (θ * t)
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [p]
    rw [norm_frame_sq hu hw ho]
    linarith only [htrig]
  · have ht : HasDerivAt (fun r => θ * r) θ t := by
      simpa using (hasDerivAt_id t).const_mul θ
    exact (ht.cos.smul_const u).add (ht.sin.smul_const w)
  · apply (sq_eq_sq₀ (norm_nonneg _) (angle_nonneg u v)).mp
    dsimp only [p']
    rw [norm_frame_sq hu hw ho]
    calc
      _ = (Real.sin (θ * t) ^ 2 + Real.cos (θ * t) ^ 2) * θ ^ 2 := by ring
      _ = _ := by rw [htrig, one_mul]

end SigmaModel.CompactMoveLipschitz
