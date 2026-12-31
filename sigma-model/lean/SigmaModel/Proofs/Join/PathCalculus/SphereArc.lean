module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Unit-sphere arcs for JoinShortArcs (L2–L4, P2:L4088–4089)
Every two unit vectors in dimension at least two admit a shortest angular arc.
-/

public section

namespace SigmaModel.JoinPathCalculus

open InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector in a space of dimension at least two has a unit perpendicular. -/
theorem exists_unit_perpendicular [FiniteDimensional ℝ E]
    (hdim : 1 < Module.finrank ℝ E) {u : E} (hu : ‖u‖ = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 := by
  have hu0 : u ≠ 0 := by
    intro e
    simp [e] at hu
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu0] at h
  have hne : (ℝ ∙ u)ᗮ ≠ ⊥ := by
    intro e
    rw [e] at h
    simp at h
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  · rw [real_inner_smul_right, ho, mul_zero]

/-- The great-circle frame works also at the two collinear endpoints. -/
private theorem exists_arc_frame [FiniteDimensional ℝ E]
    (hdim : 1 < Module.finrank ℝ E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
      v = Real.cos (angle u v) • u + Real.sin (angle u v) • w := by
  let θ := angle u v
  have hi : ⟪u, v⟫ = Real.cos θ := by
    rw [cos_angle, hu, hv, mul_one, div_one]
  have hself : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  let z := v - Real.cos θ • u
  have hzperp : ⟪u, z⟫ = 0 := by
    rw [show z = v - Real.cos θ • u from rfl, inner_sub_right, real_inner_smul_right,
      hself, hi, mul_one, sub_self]
  have hzn : ‖z‖ = Real.sin θ := by
    have hs : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
    have hsq : ‖z‖ ^ 2 = Real.sin θ ^ 2 := by
      dsimp [z]
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v, hi, hv,
        norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg z]
  by_cases hs : Real.sin θ = 0
  · obtain ⟨w, hw, hwo⟩ := exists_unit_perpendicular hdim hu
    refine ⟨w, hw, hwo, ?_⟩
    have hz : z = 0 := norm_eq_zero.mp (hzn.trans hs)
    rw [hs, zero_smul, add_zero]
    exact sub_eq_zero.mp hz
  · refine ⟨(Real.sin θ)⁻¹ • z, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
          rw [← hzn]; positivity), hzn]
      exact inv_mul_cancel₀ hs
    · rw [real_inner_smul_right, hzperp, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
      dsimp [z]
      abel

private noncomputable def circle (u w : E) (t : ℝ) : E :=
  Real.cos t • u + Real.sin t • w

private theorem circle_inner {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪u, w⟫ = 0) (s t : ℝ) :
    ⟪circle u w s, circle u w t⟫ = Real.cos (s - t) := by
  have hwu : ⟪w, u⟫ = 0 := (real_inner_comm u w).trans ho
  simp only [circle, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hw, ho, hwu]
  rw [Real.cos_sub]
  ring

private theorem circle_norm {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪u, w⟫ = 0) (t : ℝ) : ‖circle u w t‖ = 1 := by
  have h := circle_inner hu hw ho t t
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  nlinarith [norm_nonneg (circle u w t)]

/-- A path of duration at least the angle between its endpoints, with angular speed at most one.
The path waits once it reaches the endpoint. -/
theorem exists_sphere_arc [FiniteDimensional ℝ E]
    (hdim : 1 < Module.finrank ℝ E) (u v : Metric.sphere (0 : E) 1) (d : ℝ)
    (hd : angle (u : E) (v : E) ≤ d) :
    ∃ f : ℝ → Metric.sphere (0 : E) 1, f 0 = u ∧ f d = v ∧
      ∀ s ∈ Set.Icc 0 d, ∀ t ∈ Set.Icc 0 d,
        angle (f s : E) (f t : E) ≤ |s - t| := by
  have hu : ‖(u : E)‖ = 1 := by simp
  have hv : ‖(v : E)‖ = 1 := by simp
  let θ := angle (u : E) (v : E)
  have hθ : 0 ≤ θ := angle_nonneg _ _
  obtain ⟨w, hw, ho, hrep⟩ := exists_arc_frame hdim hu hv
  let f : ℝ → Metric.sphere (0 : E) 1 := fun t =>
    ⟨circle (u : E) w (min t θ), Metric.mem_sphere.mpr (by
      rw [dist_zero_right, circle_norm hu hw ho])⟩
  have hf (t : ℝ) : (f t : E) = circle (u : E) w (min t θ) := rfl
  refine ⟨f, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · rw [hf, min_eq_left hθ, circle, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero]
  · rw [hf, min_eq_right hd, circle]
    exact hrep.symm
  · intro s hs t ht
    have hst : |min s θ - min t θ| ≤ θ := by
      have hmin (r : ℝ) (hr : 0 ≤ r) : 0 ≤ min r θ := le_min hr hθ
      rw [abs_le]
      constructor <;> linarith [hmin s hs.1, hmin t ht.1, min_le_right s θ,
        min_le_right t θ]
    have he : angle (f s : E) (f t : E) = |min s θ - min t θ| := by
      rw [angle, hf s, hf t, circle_norm hu hw ho, circle_norm hu hw ho,
        circle_inner hu hw ho, mul_one, div_one, ← Real.cos_abs]
      exact Real.arccos_cos (abs_nonneg _) (hst.trans (angle_le_pi _ _))
    rw [he]
    exact (abs_min_sub_min_le_max s θ t θ).trans (by simp)

/-- On the unit sphere the Euclidean chord is bounded by the angle. -/
theorem unit_chord_le_angle {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ≤ angle u v := by
  let θ := angle u v
  have hθ : 0 ≤ θ := angle_nonneg _ _
  have hi : ⟪u, v⟫ = Real.cos θ := by rw [cos_angle, hu, hv, mul_one, div_one]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (θ / 2) = θ by ring]
  have hsq : ‖u - v‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv, hi, hcos, mul_pow, sq_abs]
    ring
  have hn : ‖u - v‖ ≤ 2 * |Real.sin (θ / 2)| := by
    nlinarith [norm_nonneg (u - v), abs_nonneg (Real.sin (θ / 2))]
  have hs := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ θ / 2)] at hs
  linarith

end SigmaModel.JoinPathCalculus
