module

public import SigmaModel.Proofs.Exp.BondTerms.CoarseGeometry
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# Fine and coarse midpoint distances for the other unassigned terms (L1407)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

theorem centre_offset_le {g : StepGrid} (hg : g.IsLawful) :
    euclNorm g.twiceCentre ≤ 2 * g.side := by
  have h := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at h
  have he : g.centreDist 0 0 = euclNorm g.twiceCentre / 2 := by
    unfold StepGrid.centreDist StepGrid.centre euclNorm
    simp only [Pi.zero_apply, Int.cast_zero, Matrix.mulVec_zero, add_zero, zero_sub]
    rw [show (-((g.twiceCentre 0 : ℝ) / 2)) ^ 2 + (-((g.twiceCentre 1 : ℝ) / 2)) ^ 2 =
        ((g.twiceCentre 0 : ℝ) ^ 2 + (g.twiceCentre 1 : ℝ) ^ 2) / 4 by ring]
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he] at h
  linarith

theorem coarsePlace_form (g : StepGrid) (f : EdgeOf Lattice) :
    g.coarsePlace f = 2 • (g.mat *ᵥ f.1) + (g.twiceCentre + g.mat *ᵥ unitStep f.2) := by
  change g.twiceCentre + g.mat *ᵥ edgePlace f = _
  rw [edgePlace_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

theorem blockPlace_form (g : StepGrid) (Y : Lattice) :
    g.blockPlace Y = 2 • (g.mat *ᵥ Y) + g.twiceCentre := by
  change g.twiceCentre + 2 • (g.mat *ᵥ Y) = _
  abel

theorem coarse_offset_le {g : StepGrid} (hg : g.IsLawful) (μ : Fin 2) :
    euclNorm (g.twiceCentre + g.mat *ᵥ unitStep μ) ≤ 3 * g.side := by
  have h := euclNorm_add_le g.twiceCentre (g.mat *ᵥ unitStep μ)
  rw [norm_mat hg, norm_unit, mul_one] at h
  linarith [centre_offset_le hg]

theorem fineRoot_place_le {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤ g.side * (euclNorm (e.1 - f.1) + 3) := by
  have h := double_offset_le e.1 f.1 (unitStep e.2) (unitStep f.2)
  rw [norm_unit, norm_unit] at h
  have hl : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hd : 0 ≤ euclNorm (e.1 - f.1) := euclNorm_nonneg _
  unfold placeDist
  rw [edgePlace_eq, edgePlace_eq]
  nlinarith only [h, hl, mul_nonneg hd (sub_nonneg.mpr hl)]

theorem fineRoot_base_le (e f : EdgeOf Lattice) :
    euclNorm (e.1 - f.1) ≤ placeDist (edgePlace e) (edgePlace f) + 1 := by
  have h := double_base_le e.1 f.1 (unitStep e.2) (unitStep f.2)
  rw [norm_unit, norm_unit] at h
  unfold placeDist
  rw [edgePlace_eq, edgePlace_eq]
  linarith

theorem fineM_place_le {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (g.coarsePlace f) ≤
      g.side * (g.centreDist e.1 f.1 / g.side + 3) := by
  rw [edgePlace_eq, coarsePlace_form, placeDist]
  have h := double_offset_le e.1 (g.mat *ᵥ f.1)
    (unitStep e.2) (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  rw [norm_unit] at h
  have hl : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hc := base_displacement hg e.1 f.1
  have h₂ := coarse_offset_le hg f.2
  have he : (g.side : ℝ) * (g.centreDist e.1 f.1 / g.side + 3) =
      g.centreDist e.1 f.1 + 3 * g.side := by
    field_simp
  rw [he]
  linarith

theorem fineM_base_le {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    euclNorm (e.1 - g.mat *ᵥ f.1) ≤ placeDist (edgePlace e) (g.coarsePlace f) + 2 * g.side := by
  rw [edgePlace_eq, coarsePlace_form, placeDist]
  have h := double_base_le e.1 (g.mat *ᵥ f.1)
    (unitStep e.2) (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  rw [norm_unit] at h
  have hl : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  linarith [coarse_offset_le hg f.2]

theorem coarseM_place_le {g : StepGrid} (hg : g.IsLawful) (Y : Lattice)
    (f : EdgeOf Lattice) :
    placeDist (g.blockPlace Y) (g.coarsePlace f) ≤ g.side * (euclNorm (Y - f.1) + 3) := by
  rw [blockPlace_form, coarsePlace_form, placeDist]
  have h := double_offset_le (g.mat *ᵥ Y) (g.mat *ᵥ f.1) g.twiceCentre
    (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  rw [← Matrix.mulVec_sub, norm_mat hg] at h
  nlinarith only [h, centre_offset_le hg, coarse_offset_le hg f.2, Nat.cast_nonneg (α := ℝ) g.side]

theorem coarseM_base_le {g : StepGrid} (hg : g.IsLawful) (Y : Lattice)
    (f : EdgeOf Lattice) :
    g.side * euclNorm (Y - f.1) ≤ placeDist (g.blockPlace Y) (g.coarsePlace f) + 3 * g.side := by
  rw [blockPlace_form, coarsePlace_form, placeDist]
  have h := double_base_le (g.mat *ᵥ Y) (g.mat *ᵥ f.1) g.twiceCentre
    (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  rw [← Matrix.mulVec_sub, norm_mat hg] at h
  linarith [centre_offset_le hg, coarse_offset_le hg f.2, Nat.cast_nonneg (α := ℝ) g.side]

end SigmaModel.BondTerms
