module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Del.CompactProfile.Coordinates
import all SigmaModel.Proofs.Del.CompactProfile.Coordinates
public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-!
# The sampling window for DelSmoothIncrement
P2:L4476–4488. The side bound keeps the short displacements in the same lattice lift.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del Sampling DelCompactProfileEnergy Bg.PathGeometry CompactQuartic

noncomputable section

variable {R : ℕ} [NeZero R]

theorem nodePoint_eq (h : ℝ) (o x : Site R R) :
    nodePoint h o x = h • latticeVector (faceLift o x) := by
  ext i
  fin_cases i <;> simp [nodePoint, latticeVector, faceLift]

theorem nodePoint_norm {h : ℝ} (hh : 0 ≤ h) (o x : Site R R) :
    ‖nodePoint h o x‖ ≤ h * siteDist x o := by
  rw [nodePoint_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, ← faceLift_stepNorm]
  exact mul_le_mul_of_nonneg_left (latticeVector_norm_le_stepNorm _) hh

theorem nodePoint_sub {h : ℝ} {o x y : Site R R}
    (hR : 2 * (siteDist x o + siteDist x y) < R) :
    nodePoint h o y - nodePoint h o x = h • latticeVector (faceLift x y) := by
  have hp : faceProject o (faceLift o x + faceLift x y) = y := by
    rw [faceProject_add, faceProject_lift, liftStep, add_comm x, sub_add_cancel]
  have hs : stepNorm (faceLift o x + faceLift x y) ≤ siteDist x o + siteDist x y := by
    rw [← faceLift_stepNorm o x, dist_comm x y, ← faceLift_stepNorm x y]
    simp only [stepNorm, Pi.add_apply]
    omega
  have hy : faceLift o y = faceLift o x + faceLift x y :=
    (congrArg (faceLift o) hp).symm.trans (faceLift_project _ _ (by omega))
  simp [nodePoint_eq, hy, latticeVector_add, smul_add]

/-- The two bounds specifying the relation of mesh, sample radius, and torus side. -/
structure Window (r h : ℝ) (R : ℕ) : Prop where
  radius : 1 ≤ r
  spacing : 0 < h
  spacing_le : h ≤ 1
  side : 100000 * (r + 5) / h < (R : ℝ)

variable {r h : ℝ}

omit [NeZero R] in
theorem Window.side_mul (H : Window r h R) : 100000 * (r + 5) < h * R := by
  simpa [mul_comm] using (div_lt_iff₀ H.spacing).mp H.side

omit [NeZero R] in
theorem Window.ceil_bound (H : Window r h R) :
    h * (Nat.ceil (r / h) : ℝ) ≤ r + h := by
  have hl := Nat.ceil_lt_add_one (div_nonneg (by linarith [H.radius]) H.spacing.le)
  have hd : h * (r / h) = r := by field_simp [H.spacing.ne']
  linarith [mul_lt_mul_of_pos_left hl H.spacing]

omit [NeZero R] in
theorem Window.change_bound (H : Window r h R) {o x : Site R R}
    (hx : x ∈ ball o (Nat.ceil (r / h))) :
    h * siteDist x o ≤ 2 * r + 2 := by
  have hd := ball_dist_le o x _ hx
  rw [dist_comm o x] at hd
  have hd' : (siteDist x o : ℝ) ≤ 2 * (Nat.ceil (r / h) : ℝ) := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_left hd' H.spacing.le, H.ceil_bound, H.spacing_le]

omit [NeZero R] in
theorem Window.sample_mem (H : Window r h R) {o x : Site R R}
    (hx : h * siteDist x o ≤ 10 * (r + 5)) :
    x ∈ ball o (Nat.ceil (100 * (r + 10) / h)) := by
  apply ball_contains_dist
  rw [dist_comm]
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ((le_div_iff₀ H.spacing).2 ?_) (Nat.le_ceil _)
  linarith [H.radius]

theorem Window.regular_mem (H : Window r h R) {o x : Site R R}
    (hx : h * siteDist x o ≤ 10 * (r + 5)) :
    nodePoint h o x ∈ joinContRegion (200 * (r + 10)) := by
  simp only [joinContRegion, Metric.mem_ball, dist_zero_right]
  linarith [nodePoint_norm H.spacing.le o x, H.radius]

theorem Window.node_displacement (H : Window r h R) {o x y : Site R R}
    (hx : h * siteDist x o ≤ 10 * (r + 5)) (hd : h * siteDist x y ≤ 1) :
    ‖nodePoint h o y - nodePoint h o x‖ ≤ h * siteDist x y := by
  have hsmall : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist x y) < R := by
    by_contra! he
    nlinarith [H.side_mul, H.radius, mul_le_mul_of_nonneg_left he H.spacing.le]
  rw [nodePoint_sub (by exact_mod_cast hsmall), norm_smul, Real.norm_eq_abs,
    abs_of_pos H.spacing]
  rw [dist_comm x y, ← faceLift_stepNorm x y]
  exact mul_le_mul_of_nonneg_left (latticeVector_norm_le_stepNorm _) H.spacing.le

end
end SigmaModel.DelSmoothIncrement
