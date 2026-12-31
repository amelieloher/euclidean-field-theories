module

public import SigmaModel.Defs.Exp.Place
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! The midpoint and centre truncation distances in `FarPrediction` (L1378–L1383). -/

public section

namespace SigmaModel.FarPrediction

open ObsTorus
open scoped Matrix

theorem place_triangle (a b c : Lattice) : placeDist a c ≤ placeDist a b + placeDist b c := by
  unfold placeDist
  rw [show a - c = (a - b) + (b - c) by abel]
  linarith [euclNorm_add_le (a - b) (b - c)]

theorem place_symm (a b : Lattice) : placeDist a b = placeDist b a := by
  unfold placeDist
  rw [← neg_sub, euclNorm_neg]

private theorem double_norm (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ x y : ℝ, (x + x) ^ 2 + (y + y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by intros; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem centre_place_distance (g : StepGrid) (x Y : Lattice) :
    placeDist (2 • x) (g.blockPlace Y) = g.centreDist x Y := by
  have hc (i : Fin 2) : (((2 • x - g.blockPlace Y : Lattice) i : ℤ) : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace, Pi.sub_apply]
    ring
  unfold placeDist euclNorm StepGrid.centreDist
  rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2) from
    fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem edge_base (e : EdgeOf Lattice) : placeDist (edgePlace e) (2 • e.1) = 1 / 2 := by
  unfold placeDist
  have he : edgePlace e - 2 • e.1 = unitStep e.2 := by
    ext i
    simp [edgePlace, two_mul]
  rw [he, ObsEnergy.unit_length]

private theorem block_distance {g : StepGrid} (hg : g.IsLawful) (Y Z : Lattice) :
    placeDist (g.blockPlace Y) (g.blockPlace Z) = g.side * euclNorm (Y - Z) := by
  unfold placeDist
  have he : g.blockPlace Y - g.blockPlace Z = 2 • (g.mat *ᵥ (Y - Z)) := by
    rw [Matrix.mulVec_sub]
    ext i
    simp [StepGrid.blockPlace, two_mul]
    ring
  rw [he, double_norm, norm_mat hg]
  ring

private theorem coarse_base {g : StepGrid} (hg : g.IsLawful) (e : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.blockPlace e.1) = g.side / 2 := by
  unfold placeDist
  have he : g.coarsePlace e - g.blockPlace e.1 = g.mat *ᵥ unitStep e.2 := by
    have hh : edgePlace e = (2 • e.1) + unitStep e.2 := by
      ext i
      simp [edgePlace, two_mul]
    ext i
    simp only [StepGrid.coarsePlace, StepGrid.blockPlace, hh, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply]
    simp [two_mul]
  rw [he, norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem root_place_bound (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤ euclNorm (e.1 - f.1) + 1 := by
  have h := place_triangle (edgePlace e) (2 • e.1) (edgePlace f)
  have h' := place_triangle (2 • e.1) (2 • f.1) (edgePlace f)
  have hm : placeDist (2 • e.1) (2 • f.1) = euclNorm (e.1 - f.1) := by
    unfold placeDist
    rw [← nsmul_sub, double_norm]
    ring
  rw [edge_base] at h
  rw [hm, place_symm (2 • f.1), edge_base] at h'
  linarith

theorem coarse_root_place_bound {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ g.side * (euclNorm (e.1 - f.1) + 1) := by
  have h := place_triangle (g.coarsePlace e) (g.blockPlace e.1) (g.coarsePlace f)
  have h' := place_triangle (g.blockPlace e.1) (g.blockPlace f.1) (g.coarsePlace f)
  rw [coarse_base hg] at h
  rw [block_distance hg, place_symm (g.blockPlace f.1), coarse_base hg] at h'
  linarith

theorem isoM_fine_place_bound {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (g.coarsePlace f) ≤ g.centreDist e.1 f.1 + g.side := by
  have h := place_triangle (edgePlace e) (2 • e.1) (g.coarsePlace f)
  have h' := place_triangle (2 • e.1) (g.blockPlace f.1) (g.coarsePlace f)
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  rw [edge_base] at h
  rw [centre_place_distance, place_symm (g.blockPlace f.1), coarse_base hg] at h'
  linarith

theorem isoM_coarse_place_bound {g : StepGrid} (hg : g.IsLawful) (Y : Lattice)
    (f : EdgeOf Lattice) :
    placeDist (g.blockPlace Y) (g.coarsePlace f) ≤ g.side * (euclNorm (Y - f.1) + 1) := by
  have h := place_triangle (g.blockPlace Y) (g.blockPlace f.1) (g.coarsePlace f)
  rw [block_distance hg, place_symm (g.blockPlace f.1), coarse_base hg] at h
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

end SigmaModel.FarPrediction
