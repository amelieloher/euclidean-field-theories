module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Reflection
public import Mathlib.Tactic.Module

/-!
# ShortestRotation

The rotation at L3830 and L4407 is the product of reflections with normals
`a` and `a + b`. Its operator displacement is the chord at L3830.
-/

public section

namespace SigmaModel.Bg

noncomputable section

namespace Shortest

theorem chord_sq {n : ℕ} (a b : Sph n) :
    dist a b ^ 2 = 2 - 2 * inner ℝ (a : Amb n) (b : Amb n) := by
  change dist (a : Amb n) (b : Amb n) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_spin, norm_spin]
  ring

theorem rotation_apply {n : ℕ} (a b v : Amb n) :
    shortestRotation a b v =
      v - ((1 + inner ℝ a b)⁻¹ * inner ℝ (a + b) v) • (a + b) +
        (2 * inner ℝ a v) • b := by
  simp only [shortestRotation, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_smul]

theorem rotation_self {n : ℕ} (a : Sph n) :
    shortestRotation a a = ContinuousLinearMap.id ℝ (Amb n) := by
  ext v : 1
  rw [rotation_apply, ContinuousLinearMap.id_apply, inner_self_spin, inner_add_left]
  module

private theorem sum_inner_self {n : ℕ} (a b : Sph n) :
    inner ℝ ((a : Amb n) + (b : Amb n)) ((a : Amb n) + (b : Amb n)) =
      2 * (1 + inner ℝ (a : Amb n) (b : Amb n)) := by
  simp only [inner_add_left, inner_add_right, inner_self_spin,
    real_inner_comm (a : Amb n) (b : Amb n)]
  ring

private theorem rotation_reflections {n : ℕ} (a b : Sph n)
    (h : -1 < inner ℝ (a : Amb n) (b : Amb n)) :
    shortestRotation a b = reflectionProduct (a : Amb n) ((a : Amb n) + (b : Amb n)) := by
  let c := inner ℝ (a : Amb n) (b : Amb n)
  have hc : 1 + c ≠ 0 := ne_of_gt (by dsimp [c]; linarith)
  ext v : 1
  rw [reflectionProduct_apply, rotation_apply, reflection_apply, reflection_apply,
    sum_inner_self, inner_self_spin]
  have hsum : inner ℝ ((a : Amb n) + (b : Amb n)) (a : Amb n) = 1 + c := by
    rw [inner_add_left, inner_self_spin, real_inner_comm (a : Amb n) (b : Amb n)]
  simp only [div_one, inner_sub_right, real_inner_smul_right, hsum]
  change _ - ((1 + c)⁻¹ * inner ℝ ((a : Amb n) + (b : Amb n)) v) • _ + _ = _
  have hcoef :
      (2 / (2 * (1 + c))) *
          (inner ℝ ((a : Amb n) + (b : Amb n)) v - (2 * inner ℝ (a : Amb n) v) * (1 + c)) =
        (1 + c)⁻¹ * inner ℝ ((a : Amb n) + (b : Amb n)) v - 2 * inner ℝ (a : Amb n) v := by
    field_simp
  rw [hcoef]
  module

private theorem rotation_sends {n : ℕ} (a b : Sph n)
    (h : -1 < inner ℝ (a : Amb n) (b : Amb n)) :
    shortestRotation a b a = (b : Amb n) := by
  rw [rotation_apply, inner_add_left, inner_self_spin, real_inner_comm (a : Amb n) (b : Amb n),
    inv_mul_cancel₀ (show 1 + inner ℝ (a : Amb n) (b : Amb n) ≠ 0 from ne_of_gt (by linarith))]
  module

private theorem projection_inequality {n : ℕ} (a b : Sph n) (v : Amb n) :
    let c := inner ℝ (a : Amb n) (b : Amb n)
    let x := inner ℝ (a : Amb n) v
    let y := inner ℝ (b : Amb n) v
    (y - c * x) ^ 2 ≤ (1 - c ^ 2) * (‖v‖ ^ 2 - x ^ 2) := by
  dsimp only
  let c := inner ℝ (a : Amb n) (b : Amb n)
  let x := inner ℝ (a : Amb n) v
  let y := inner ℝ (b : Amb n) v
  change (y - c * x) ^ 2 ≤ (1 - c ^ 2) * (‖v‖ ^ 2 - x ^ 2)
  let t : Amb n := (b : Amb n) - c • (a : Amb n)
  let p : Amb n := v - x • (a : Amb n)
  have htp : inner ℝ t p = y - c * x := by
    simp only [t, p, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_spin, real_inner_comm (a : Amb n) (b : Amb n)]
    change y - c * x - (x * c - x * (c * 1)) = _
    ring
  have ht : ‖t‖ ^ 2 = 1 - c ^ 2 := by
    dsimp only [t]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_spin, norm_spin,
      real_inner_smul_right, real_inner_comm (a : Amb n) (b : Amb n), mul_one, sq_abs]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 = _
    ring
  have hp : ‖p‖ ^ 2 = ‖v‖ ^ 2 - x ^ 2 := by
    dsimp only [p]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_spin,
      real_inner_smul_right, real_inner_comm (a : Amb n) v, mul_one, sq_abs]
    change ‖v‖ ^ 2 - 2 * (x * x) + x ^ 2 = _
    ring
  have hb := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg t) (norm_nonneg p))).mpr
    (abs_real_inner_le_norm t p)
  rwa [sq_abs, htp, mul_pow, ht, hp] at hb

private theorem rotation_distance_bound {n : ℕ} (a b : Sph n)
    (h : -1 < inner ℝ (a : Amb n) (b : Amb n))
    (hi : ∀ v : Amb n, ‖shortestRotation (a : Amb n) (b : Amb n) v‖ = ‖v‖) (v : Amb n) :
    ‖shortestRotation a b v - v‖ ≤ dist a b * ‖v‖ := by
  let c := inner ℝ (a : Amb n) (b : Amb n)
  let x := inner ℝ (a : Amb n) v
  let y := inner ℝ (b : Amb n) v
  have hc : 0 < 1 + c := by dsimp [c]; linarith
  have hd : (1 + c) * ‖shortestRotation a b v - v‖ ^ 2 =
      2 * ((1 - c ^ 2) * x ^ 2 + (y - c * x) ^ 2) := by
    rw [norm_sub_sq_real, hi, rotation_apply]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    change (1 + c) * (‖v‖ ^ 2 - 2 * (‖v‖ ^ 2 - ((1 + c)⁻¹ * (x + y)) * (x + y)
      + (2 * x) * y) + ‖v‖ ^ 2) = _
    field_simp [ne_of_gt hc]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _))).mp
  apply le_of_mul_le_mul_left _ hc
  rw [hd, mul_pow, chord_sq]
  change _ ≤ (1 + c) * ((2 - 2 * c) * ‖v‖ ^ 2)
  have hp := projection_inequality a b v
  change (y - c * x) ^ 2 ≤ (1 - c ^ 2) * (‖v‖ ^ 2 - x ^ 2) at hp
  nlinarith only [hp]

end Shortest

open Shortest in
theorem ShortestRotation.proof : ShortestRotation.Stmt := by
  intro n a b h
  dsimp only
  have hR := rotation_reflections a b h
  have hi (v : Amb n) : ‖shortestRotation a b v‖ = ‖v‖ := by
    rw [hR]
    exact reflectionProduct_norm _ _ v
  have hs := rotation_sends a b h
  refine ⟨hi, hs, ?_, ?_, ?_⟩
  · rw [hR]
    apply two_reflections_det (spin_ne_zero a)
    intro hz
    have hh := sum_inner_self a b
    rw [hz, inner_zero_left] at hh
    linarith
  · apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ dist_nonneg (rotation_distance_bound a b h hi)
    · have hv := (shortestRotation a b - ContinuousLinearMap.id ℝ (Amb n)).le_opNorm (a : Amb n)
      simpa [sub_apply, hs, norm_spin, dist_comm a b, Subtype.dist_eq,
        dist_eq_norm] using hv
  · intro v ha hb
    simp [rotation_apply, inner_add_left, ha, hb]

end

end SigmaModel.Bg
