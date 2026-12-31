module

public import SigmaModel.Statements.Bg.Sphere.ZonalSmoothing
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sphere graph coordinates for zonal smoothing (L3275–L3285)
-/

@[expose] public section

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

def height (e : Sph n) (z : Amb n) : ℝ := inner ℝ (e : Amb n) z

theorem height_add (e : Sph n) (z w : Amb n) :
    height e (z + w) = height e z + height e w := by simp [height, inner_add_right]

theorem height_smul (e : Sph n) (a : ℝ) (z : Amb n) :
    height e (a • z) = a * height e z := by simp [height, inner_smul_right]

@[simp] theorem height_self (e : Sph n) : height e e = 1 := by simp [height]

theorem continuous_height (e : Sph n) : Continuous (height e) :=
  (innerSL ℝ (e : Amb n)).continuous

theorem continuous_proj (e : Sph n) : Continuous (spinProj (e : Amb n)) :=
  continuous_id.sub ((continuous_height e).smul continuous_const)

@[simp] theorem height_proj (e : Sph n) (z : Amb n) :
    height e (spinProj (e : Amb n) z) = 0 := by
  simp [height, spinProj, inner_sub_right, inner_smul_right]

theorem proj_smul (e : Sph n) (a : ℝ) (z : Amb n) :
    spinProj (e : Amb n) (a • z) = a • spinProj (e : Amb n) z := by
  simp [spinProj, inner_smul_right, smul_sub, smul_smul]

theorem axis_add_proj (e : Sph n) (z : Amb n) :
    height e z • (e : Amb n) + spinProj (e : Amb n) z = z := by
  simp [height, spinProj]

theorem norm_sq_axis_add (e : Sph n) {v : Amb n} (hv : height e v = 0) (a : ℝ) :
    ‖a • (e : Amb n) + v‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp [real_inner_smul_left, show inner ℝ (e : Amb n) v = 0 from hv, norm_smul, sq_abs]

theorem norm_sq_proj (e : Sph n) (z : Amb n) :
    ‖spinProj (e : Amb n) z‖ ^ 2 = ‖z‖ ^ 2 - height e z ^ 2 := by
  have h := norm_sq_axis_add e (height_proj e z) (height e z)
  rw [axis_add_proj] at h
  linarith

theorem dist_sq_sph (e v : Sph n) : dist e v ^ 2 = 2 * (1 - height e v) := by
  change ‖(e : Amb n) - (v : Amb n)‖ ^ 2 = _
  rw [norm_sub_sq_real]
  simp [height]
  ring

def graph (e : Sph n) (v : Amb n) : Amb n :=
  Real.sqrt (1 - ‖v‖ ^ 2) • (e : Amb n) + v

theorem graph_norm (e : Sph n) {v : Amb n} (hv : height e v = 0)
    (hv' : ‖v‖ ≤ 1) : ‖graph e v‖ = 1 := by
  have h := norm_sq_axis_add e hv (Real.sqrt (1 - ‖v‖ ^ 2))
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg v])] at h
  have h' : ‖graph e v‖ ^ 2 = 1 := by dsimp [graph]; linarith
  nlinarith [norm_nonneg (graph e v)]

theorem graph_proj (e v : Sph n) (h : 0 ≤ height e v) :
    graph e (spinProj (e : Amb n) (v : Amb n)) = v := by
  simp only [graph, norm_sq_proj, norm_eq_of_mem_sphere, one_pow, sub_sub_cancel,
    Real.sqrt_sq h, axis_add_proj]

end

end SigmaModel.Bg.ZonalWeighted
