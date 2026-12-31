module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm

/-! Bounds on the derivative weights used in MassAngleTrial, L6342 and L6361–L6365. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassTrial

open Bg

variable {n : ℕ}

noncomputable abbrev rotation (A : Matrix (Fin n) (Fin n) ℝ) : Amb n →L[ℝ] Amb n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A

theorem plane_rotation_skew (i j : Fin n) : SpinSkew (rotation (planeGen i j)) := by
  have hA : star (planeGen i j) = -planeGen i j := by
    change (planeGen i j).conjTranspose = -planeGen i j
    simp [planeGen, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_single, neg_sub]
  have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) (planeGen i j)
  rw [hA, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
  intro u v
  have he : ContinuousLinearMap.adjoint (rotation (planeGen i j)) =
      -rotation (planeGen i j) := h.symm
  rw [← ContinuousLinearMap.adjoint_inner_right, he]
  simp

theorem skew_self {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A) (u : Amb n) :
    ⟪A u, u⟫_ℝ = 0 := by
  linarith [hA u u, real_inner_comm u (A u)]

theorem chord_one_le (α : ℝ) (u v : Amb n) : 1 ≤ massChord α u v := by
  unfold massChord
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by
      have h := mul_nonneg (sq_nonneg α) (sq_nonneg ‖u - v‖)
      linarith)

theorem chord_ge {α : ℝ} (hα : 0 ≤ α) (u v : Amb n) :
    α * ‖u-v‖ ≤ massChord α u v := by
  unfold massChord
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  ring_nf
  linarith

theorem chord_change {α : ℝ} (hα : 0 ≤ α) (u w v : Amb n) :
    |massChord α u v - massChord α w v| ≤ α * ‖u-w‖ := by
  have aux (x y : Amb n) : massChord α x v ≤ massChord α y v + α * ‖x-y‖ := by
    have hn : α * ‖x-v‖ ≤ α * ‖y-v‖ + α * ‖x-y‖ := by
      have he := norm_add_le (x-y) (y-v)
      rw [show x-y+(y-v) = x-v by abel] at he
      nlinarith [mul_le_mul_of_nonneg_left he hα]
    have hsq (x : Amb n) : massChord α x v ^ 2 = 1 + (α * ‖x-v‖)^2 := by
      rw [massChord, Real.sq_sqrt (by positivity)]
      ring
    apply (sq_le_sq₀ (by linarith [chord_one_le α x v])
      (by linarith [chord_one_le α y v, mul_nonneg hα (norm_nonneg (x-y))])).mp
    rw [hsq x]
    have hm := chord_ge hα y v
    have hs := hsq y
    nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hα (norm_nonneg (x-y))),
      (sq_le_sq₀ (mul_nonneg hα (norm_nonneg (x-v)))
        (by positivity : 0 ≤ α * ‖y-v‖ + α * ‖x-y‖)).mpr hn]
  rw [abs_le]
  have hh := aux w u
  rw [norm_sub_rev w u] at hh
  exact ⟨by linarith, by linarith [aux u w]⟩

theorem weight_bound {α : ℝ} (hα : 0 ≤ α) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : SpinSkew (rotation A)) (u v : Amb n) (hv : ‖v‖ ≤ 1) :
    |massAngleWeight α A u v| ≤ ‖rotation A‖ := by
  have hpos : 0 < massChord α u v := by linarith [chord_one_le α u v]
  have he : ⟪rotation A u, v⟫_ℝ = ⟪rotation A (u-v), v⟫_ℝ := by
    rw [map_sub, inner_sub_left, skew_self hA v, sub_zero]
  change |α * ⟪rotation A u, v⟫_ℝ / massChord α u v| ≤ _
  rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hpos, div_le_iff₀ hpos, he]
  calc
    _ ≤ α * (‖rotation A (u-v)‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hα
    _ ≤ α * (‖rotation A‖ * ‖u-v‖) := by
      apply mul_le_mul_of_nonneg_left _ hα
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_one _) |>.trans
        ((rotation A).le_opNorm _)
    _ = ‖rotation A‖ * (α * ‖u-v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (chord_ge hα u v) (norm_nonneg _)

theorem weight_change {α : ℝ} (hα : 0 ≤ α)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : SpinSkew (rotation A))
    (u w v : Amb n) (hv : ‖v‖ ≤ 1) :
    |massAngleWeight α A u v - massAngleWeight α A w v| ≤
      2 * ‖rotation A‖ * α * ‖u-w‖ := by
  let f := massChord α u v
  let g := massChord α w v
  have hf : 1 ≤ f := chord_one_le α u v
  have hg : 1 ≤ g := chord_one_le α w v
  have hf0 : 0 < f := by linarith
  have hg0 : 0 < g := by linarith
  let p := massAngleWeight α A u v
  let q := massAngleWeight α A w v
  have he : (p-q)*f = α * ⟪rotation A (u-w), v⟫_ℝ + q*(g-f) := by
    change (α * ⟪rotation A u, v⟫_ℝ / f -
      α * ⟪rotation A w, v⟫_ℝ / g) * f =
        α * ⟪rotation A (u-w), v⟫_ℝ + α * ⟪rotation A w, v⟫_ℝ / g * (g-f)
    rw [map_sub, inner_sub_left]
    field_simp
    ring
  have hq : |q| ≤ ‖rotation A‖ := weight_bound hα hA w v hv
  have hfg : |g-f| ≤ α * ‖u-w‖ := by
    rw [abs_sub_comm]
    exact chord_change hα u w v
  have hnum : |α * ⟪rotation A (u-w), v⟫_ℝ| ≤ α * (‖rotation A‖ * ‖u-w‖) := by
    rw [abs_mul, abs_of_nonneg hα]
    apply mul_le_mul_of_nonneg_left _ hα
    calc
      _ ≤ ‖rotation A (u-w)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖rotation A (u-w)‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (rotation A).le_opNorm _
  calc
    |p-q| ≤ |p-q| * f := le_mul_of_one_le_right (abs_nonneg _) hf
    _ = |(p-q)*f| := by rw [abs_mul, abs_of_pos hf0]
    _ ≤ |α * ⟪rotation A (u-w), v⟫_ℝ| + |q| * |g-f| := by
      rw [he, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ α * (‖rotation A‖ * ‖u-w‖) + ‖rotation A‖ * (α * ‖u-w‖) :=
      add_le_add hnum (mul_le_mul hq hfg (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end SigmaModel.MassTrial
