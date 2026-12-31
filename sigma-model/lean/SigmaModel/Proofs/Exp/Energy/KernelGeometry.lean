module

public import SigmaModel.Proofs.Exp.Energy.Geometry
public import SigmaModel.Proofs.Exp.Energy.KernelCut

/-! Geometry of the cutoff entries in EnergyLowerAt (L1206, L1262). -/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

theorem plane_place_symm (a b : Lattice) : placeDist a b = placeDist b a := by
  unfold placeDist
  rw [← ObsTorus.euclNorm_neg (a - b), neg_sub]

theorem plane_place_triangle (a b c : Lattice) :
    placeDist a c ≤ placeDist a b + placeDist b c := by
  unfold placeDist
  have h := ObsTorus.euclNorm_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  linarith

theorem plane_place_shift (a b v : Lattice) :
    placeDist (a + v) (b + v) = placeDist a b := by
  unfold placeDist
  rw [add_sub_add_right_eq_sub]

theorem block_place_plane (g : StepGrid) (hg : g.IsLawful) (Y Z : Lattice) :
    placeDist (g.blockPlace Y) (g.blockPlace Z) = g.side * euclNorm (Y - Z) := by
  unfold placeDist
  have e : g.blockPlace Y - g.blockPlace Z = 2 • (g.mat *ᵥ (Y - Z)) := by
    rw [Matrix.mulVec_sub]
    funext i
    simp [StepGrid.blockPlace]
    ring
  rw [e, eucl_double, ObsTorus.norm_mat hg]
  ring

theorem fine_place_bound (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤ euclNorm (e.1 - f.1) + 1 := by
  have h₀ := plane_place_triangle (edgePlace e) (2 • e.1) (edgePlace f)
  have h₁ := plane_place_triangle (2 • e.1) (2 • f.1) (edgePlace f)
  rw [edge_base_dist] at h₀
  rw [plane_place_symm (2 • f.1), edge_base_dist] at h₁
  have he : placeDist (2 • e.1) (2 • f.1) = euclNorm (e.1 - f.1) := by
    rw [placeDist, ← nsmul_sub, eucl_double]
    ring
  rw [he] at h₁
  linarith

theorem coarse_place_bound (g : StepGrid) (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) ≤
      g.side * (euclNorm (e.1 - f.1) + 1) := by
  have h₀ := plane_place_triangle (g.coarsePlace e) (g.blockPlace e.1) (g.coarsePlace f)
  have h₁ := plane_place_triangle (g.blockPlace e.1) (g.blockPlace f.1) (g.coarsePlace f)
  rw [coarse_base_dist g hg] at h₀
  rw [plane_place_symm (g.blockPlace f.1), coarse_base_dist g hg, block_place_plane g hg] at h₁
  linarith

theorem isoM_fine_place_bound (g : StepGrid) (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (g.coarsePlace f) ≤ g.centreDist e.1 f.1 + g.side := by
  have h₀ := plane_place_triangle (edgePlace e) (2 • e.1) (g.coarsePlace f)
  have h₁ := plane_place_triangle (2 • e.1) (g.blockPlace f.1) (g.coarsePlace f)
  rw [edge_base_dist] at h₀
  rw [plane_place_symm (g.blockPlace f.1), coarse_base_dist g hg, block_site_dist] at h₁
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  linarith

theorem isoM_coarse_place_bound (g : StepGrid) (hg : g.IsLawful) (Y : Lattice)
    (f : EdgeOf Lattice) :
    placeDist (g.blockPlace Y) (g.coarsePlace f) ≤
      g.side * (euclNorm (Y - f.1) + 1) := by
  have h := plane_place_triangle (g.blockPlace Y) (g.blockPlace f.1) (g.coarsePlace f)
  rw [block_place_plane g hg, plane_place_symm (g.blockPlace f.1), coarse_base_dist g hg] at h
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

theorem plaquette_base_dist (g : StepGrid) (hg : g.IsLawful) (Y : Lattice) :
    placeDist (g.plaquettePlace Y) (g.blockPlace Y) ≤ g.side := by
  have h : g.plaquettePlace Y - g.blockPlace Y = g.mat *ᵥ (fun _ => 1) := by
    have he : (fun ν => 2 * Y ν + 1) = 2 • Y + (fun _ => 1) := by
      funext i
      simp
    unfold StepGrid.plaquettePlace StepGrid.blockPlace
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp
  rw [placeDist, h, ObsTorus.norm_mat hg]
  have hle : euclNorm (fun _ => 1) ≤ 2 := by
    unfold euclNorm
    norm_num
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) g.side)]

theorem isoN_plaquette_place_bound (g : StepGrid) (hg : g.IsLawful) (Y : Lattice)
    (f : EdgeOf Lattice) :
    placeDist (g.plaquettePlace Y) (g.coarsePlace f) ≤
      g.side * (euclNorm (Y - f.1) + 2) := by
  have h := plane_place_triangle (g.plaquettePlace Y) (g.blockPlace Y) (g.coarsePlace f)
  have h₀ := plaquette_base_dist g hg Y
  have h₁ := isoM_coarse_place_bound g hg Y f
  linarith

end SigmaModel.EnergyLowerAt
