module

public import SigmaModel.Proofs.Exp.CentreChords.Place
public import SigmaModel.Proofs.Exp.CentreChords.MeanLocal
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.FreeStep.Grid
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Affine stencils for CentreChords (L1237–L1247, L1378–L1395)

The window, row kernel and physical vector read only the retained neighbourhood.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.CentreChords

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

def rowLoc (h : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

def coarseLoc (r : RowOf G') : Lattice := X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)

theorem fine_root_range (e f : EdgeOf G) (h : X.ker.root e f ≠ 0) :
    X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) ≤ cutRange X.M := by
  classical
  change foldKernel (fun e => (X.T.lift e.1, e.2))
    (fun e => (X.T.proj e.1, e.2)) (X.cutO.root) e f ≠ 0 at h
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h
  have ht : placeDist (edgePlace (X.T.lift e.1, e.2)) (edgePlace z) ≤ cutRange X.M := by
    by_contra! hl
    exact hn (by simp [StepData.cutO, StepOps.cut, hl.not_ge])
  rcases z with ⟨z, i⟩
  have hf : f = (X.T.proj z, i) := hz.symm
  rw [hf, place_symm, bond_place_project, place_symm]
  exact (place_le_zero X.T _ _).trans ht

theorem coarse_root_range (hc : X.T.IsCoarse X.g X.T') (e f : EdgeOf G')
    (h : X.ker.root' e f ≠ 0) :
    X.T.placeDist (coarseLoc X (0, e)) (coarseLoc X (0, f)) ≤ cutRange X.M := by
  classical
  change foldKernel (fun e => (X.T'.lift e.1, e.2))
    (fun e => (X.T'.proj e.1, e.2)) X.cutO.root' e f ≠ 0 at h
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h
  have ht : placeDist (X.g.coarsePlace (X.T'.lift e.1, e.2))
      (X.g.coarsePlace z) ≤ cutRange X.M := by
    by_contra! hl
    exact hn (by simp [StepData.cutO, StepOps.cut, hl.not_ge])
  rcases z with ⟨z, i⟩
  have hf : f = (X.T'.proj z, i) := hz.symm
  rw [hf, coarseLoc, coarseLoc, place_symm, coarse_place_project hc, place_symm]
  exact (place_le_zero X.T _ _).trans ht

theorem iso_range (hc : X.T.IsCoarse X.g X.T') (h : RowOf G ⊕ G') (r : RowOf G')
    (hn : X.ker.isoM h r ≠ 0) :
    X.T.placeDist (rowLoc X h) (coarseLoc X r) ≤ cutRange X.M := by
  classical
  change foldKernel (Sum.map (Prod.map id (fun e => (X.T.lift e.1, e.2))) X.T'.lift)
    (Prod.map id (fun e => (X.T'.proj e.1, e.2))) X.cutO.isoM h r ≠ 0 at hn
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero hn
  let a := Sum.elim (fun ρ : RowOf Lattice => edgePlace ρ.2) X.g.blockPlace
    (Sum.map (Prod.map id (fun e => (X.T.lift e.1, e.2))) X.T'.lift h)
  have ht : placeDist a (X.g.coarsePlace z.2) ≤ cutRange X.M := by
    by_contra! hl
    exact hn (by simp only [StepData.cutO, StepOps.cut]; exact ite_eq_right hl.not_ge)
  have ha : rowLoc X h = a := by cases h <;> rfl
  rcases z with ⟨i, z, j⟩
  have hr : r = (i, X.T'.proj z, j) := hz.symm
  rw [ha, hr, coarseLoc, place_symm, coarse_place_project hc, place_symm]
  exact (place_le_zero X.T _ _).trans ht

theorem fine_tip_place (e : EdgeOf G) :
    X.T.placeDist (X.T.sitePlace (X.T.tip e)) (X.T.bondPlace e) ≤ 1 / 2 := by
  have he : X.T.tip e = X.T.proj (X.T.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, X.T.proj_lift]
  rw [he, site_place_project]
  refine (place_le_zero X.T _ _).trans ?_
  rw [Periods.bondPlace, edge_place_eq,
    show 2 • (X.T.lift e.1 + unitStep e.2) -
      (2 • X.T.lift e.1 + unitStep e.2) = unitStep e.2 by abel,
    ObsEnergy.unit_length]

theorem coarse_end_place (hc : X.T.IsCoarse X.g X.T') (hg : X.g.IsLawful)
    (e : EdgeOf G') :
    X.T.placeDist (X.g.blockPlace (X.T'.lift e.1)) (coarseLoc X (0, e)) ≤ X.g.side / 2 ∧
    X.T.placeDist (X.g.blockPlace (X.T'.lift (X.T'.tip e))) (coarseLoc X (0, e)) ≤
      X.g.side / 2 := by
  have he : X.T'.tip e = X.T'.proj (X.T'.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, X.T'.proj_lift]
  have hloc : coarseLoc X (0, e) = X.g.blockPlace (X.T'.lift e.1) +
      X.g.mat *ᵥ unitStep e.2 := by
    unfold coarseLoc StepGrid.coarsePlace
    rw [edge_place_eq, Matrix.mulVec_add, Matrix.mulVec_smul, block_place_eq]
    funext j
    simp only [Pi.add_apply]
    abel
  rw [he, block_place_project hc]
  constructor
  · refine (place_le_zero X.T _ _).trans ?_
    rw [hloc, sub_add_cancel_left, ObsTorus.euclNorm_neg, ObsTorus.norm_mat hg,
      ObsEnergy.unit_length, mul_one]
  · refine (place_le_zero X.T _ _).trans ?_
    rw [hloc, block_place_eq, Matrix.mulVec_add, block_place_eq,
      show X.g.twiceCentre + 2 • (X.g.mat *ᵥ X.T'.lift e.1 +
          X.g.mat *ᵥ unitStep e.2) -
        (X.g.twiceCentre + 2 • (X.g.mat *ᵥ X.T'.lift e.1) +
          X.g.mat *ᵥ unitStep e.2) = X.g.mat *ᵥ unitStep e.2 by abel,
      ObsTorus.norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem row_range (hc : X.T.IsCoarse X.g X.T') (hg : X.g.IsLawful)
    (havg : X.O.avg = X.g.avg) (h : RowOf G ⊕ G') (x : G) (hn : X.rowK h x ≠ 0) :
    X.T.placeDist (X.T.sitePlace x) (rowLoc X h) ≤ cutRange X.M + X.g.side + 1 := by
  classical
  cases h with
  | inl r =>
    change rowKer X.T.step X.S.c₀ X.ker.root r x ≠ 0 at hn
    have hz (e : EdgeOf G) (he : gradKer X.T.step e x ≠ 0) :
        X.T.placeDist (X.T.sitePlace x) (X.T.bondPlace e) ≤ 1 / 2 := by
      rcases ObsEnergy.gradKer_ne_zero he with h | h
      · rw [h, place_symm]; exact bond_place_near_base X.T e
      · rw [h]; exact fine_tip_place X e
    unfold rowKer at hn
    split_ifs at hn with hi
    · have h := hz r.2 (right_ne_zero_of_mul hn)
      change X.T.placeDist (X.T.sitePlace x) (X.T.bondPlace r.2) ≤ _
      linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side]
    · obtain ⟨e, he, hx⟩ := ObsEnergy.kerMul_ne_zero hn
      change X.T.placeDist (X.T.sitePlace x) (X.T.bondPlace r.2) ≤ _
      have h := place_triangle X.T (X.T.sitePlace x) (X.T.bondPlace e) (X.T.bondPlace r.2)
      rw [place_symm X.T (X.T.bondPlace e) (X.T.bondPlace r.2)] at h
      linarith [hz e hx, fine_root_range X r.2 e he, Nat.cast_nonneg (α := ℝ) X.g.side]
  | inr Y =>
    have ha : foldKernel X.T'.lift X.T.proj X.g.avg Y x ≠ 0 := by
      change -(foldKernel X.T'.lift X.T.proj X.O.avg Y x) ≠ 0 at hn
      simpa [havg] using hn
    obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero ha
    have hidx : X.g.index z = X.T'.lift Y := by
      by_contra h
      exact hn (ObsFold.avg_eq_zero_of_index_ne hg h)
    have hp : X.T.blockOf X.g X.T' x = Y := by
      rw [← hz, DriftHighPrediction.blockOf_project hg hc, hidx, X.T'.proj_lift]
    change X.T.placeDist (X.T.sitePlace x) (X.g.blockPlace (X.T'.lift Y)) ≤ _
    rw [← hp]
    exact (place_near_parent hg X.T X.T' hc x).trans (by
      linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)])

end SigmaModel.CentreChords
