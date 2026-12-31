module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chord bounds for unit vectors
The angle comparison for JoinStepTaylor, for Lemma B,
replacing P2:L4162–4171.
-/

public section

namespace SigmaModel.Tools

open InnerProductGeometry

/-- Arc length on the unit sphere is bounded by π/2 times the chord length. -/
theorem unit_angle_le_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ Real.pi / 2 * ‖x - y‖ := by
  let θ := angle x y
  have hθ : 0 ≤ θ := angle_nonneg _ _
  have hc := Real.cos_le_one_sub_mul_cos_sq
    (show |θ| ≤ Real.pi by rw [abs_of_nonneg hθ]; exact angle_le_pi _ _)
  have hi : Real.cos θ = inner ℝ x y := by
    simp [θ, cos_angle, hx, hy]
  have hs : (2 / Real.pi * θ) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, ← hi]
    calc
      _ = 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by ring
      _ ≤ _ := by linarith
  have h := (sq_le_sq₀ (by positivity : 0 ≤ 2 / Real.pi * θ) (norm_nonneg _)).mp hs
  calc
    angle x y = Real.pi / 2 * (2 / Real.pi * θ) := by
      change θ = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end SigmaModel.Tools
