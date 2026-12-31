module

public import SigmaModel.Proofs.Exp.FarResidual.LocalGeometry
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Plane truncation distances for FarResidual (L1378–L1389)

Moving from edge bases to midpoints changes the exponential budget by a bounded factor.
-/

public section

namespace SigmaModel.FarResidual

open ObsTorus
open scoped Matrix

theorem plane_triangle (a b c : Lattice) : placeDist a c ≤ placeDist a b + placeDist b c := by
  unfold placeDist
  rw [show a - c = (a - b) + (b - c) by abel]
  linarith [euclNorm_add_le (a - b) (b - c)]

theorem plane_symm (a b : Lattice) : placeDist a b = placeDist b a := by
  unfold placeDist
  rw [← euclNorm_neg (b - a), neg_sub]

theorem plane_fine_mid (e : EdgeOf Lattice) :
    placeDist (edgePlace e) (2 • e.1) = 1 / 2 := by
  unfold placeDist
  rw [show edgePlace e - 2 • e.1 = unitStep e.2 by ext i; simp [edgePlace],
    ObsEnergy.unit_length]

theorem plane_coarse_mid {g : StepGrid} (hg : g.IsLawful) (f : EdgeOf Lattice) :
    placeDist (g.coarsePlace f) (g.blockPlace f.1) = g.side / 2 := by
  have he : edgePlace f = 2 • f.1 + unitStep f.2 := by ext i; simp [edgePlace]
  unfold placeDist StepGrid.coarsePlace StepGrid.blockPlace
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdiff : (fun μ => g.twiceCentre μ +
    (2 • (g.mat *ᵥ f.1) + g.mat *ᵥ unitStep f.2) μ) -
    (fun μ => g.twiceCentre μ + 2 * (g.mat *ᵥ f.1) μ) =
      g.mat *ᵥ unitStep f.2 := by
    ext i
    simp
  rw [hdiff, norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem plane_centres {g : StepGrid} (hg : g.IsLawful) (Y Z : Lattice) :
    placeDist (g.blockPlace Y) (g.blockPlace Z) = g.side * euclNorm (Y - Z) := by
  unfold placeDist
  rw [show g.blockPlace Y - g.blockPlace Z = 2 • (g.mat *ᵥ (Y - Z)) by
    rw [Matrix.mulVec_sub]
    ext i
    simp [StepGrid.blockPlace]
    ring, norm_double, norm_mat hg]
  ring

theorem root_distance (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤ euclNorm (e.1 - f.1) + 1 := by
  have h := plane_triangle (edgePlace e) (2 • e.1) (edgePlace f)
  have h' := plane_triangle (2 • e.1) (2 • f.1) (edgePlace f)
  have he : placeDist (2 • e.1) (2 • f.1) = euclNorm (e.1 - f.1) := by
    unfold placeDist
    rw [← nsmul_sub, norm_double]
    ring
  rw [plane_fine_mid] at h
  rw [he, plane_symm (2 • f.1), plane_fine_mid] at h'
  linarith

theorem coarse_root_distance {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ g.side * (euclNorm (e.1 - f.1) + 1) := by
  have h := plane_triangle (g.coarsePlace e) (g.blockPlace e.1) (g.coarsePlace f)
  have h' := plane_triangle (g.blockPlace e.1) (g.blockPlace f.1) (g.coarsePlace f)
  rw [plane_coarse_mid hg] at h
  rw [plane_centres hg, plane_symm (g.blockPlace f.1), plane_coarse_mid hg] at h'
  linarith

theorem fine_M_distance {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (g.coarsePlace f) ≤ g.centreDist e.1 f.1 + (g.side + 1) / 2 := by
  have h := plane_triangle (edgePlace e) (2 • e.1) (g.coarsePlace f)
  have h' := plane_triangle (2 • e.1) (g.blockPlace f.1) (g.coarsePlace f)
  rw [plane_fine_mid] at h
  rw [centre_place_distance, plane_symm (g.blockPlace f.1), plane_coarse_mid hg] at h'
  linarith

theorem coarse_M_distance {g : StepGrid} (hg : g.IsLawful) (Y : Lattice) (f : EdgeOf Lattice) :
    placeDist (g.blockPlace Y) (g.coarsePlace f) ≤
      g.side * (euclNorm (Y - f.1) + 1 / 2) := by
  have h := plane_triangle (g.blockPlace Y) (g.blockPlace f.1) (g.coarsePlace f)
  rw [plane_centres hg, plane_symm (g.blockPlace f.1), plane_coarse_mid hg] at h
  linarith

end SigmaModel.FarResidual
