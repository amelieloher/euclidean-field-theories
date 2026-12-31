module

public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Energy.Geometry

/-! Block radii and finite stencils for LiftUncutRange, L3950 and L4016. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

open Tools LiftUncut

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

noncomputable abbrev auxFinePeriod := (liftAux L D.strength).per 0
noncomputable abbrev auxCoarsePeriod := (liftAux L D.strength).per 1

local notation "T" => auxFinePeriod D
local notation "U" => auxCoarsePeriod D
local notation "s" => Real.log D.strength

/-- Fine-unit distance of an output block from a source block. -/
@[expose] noncomputable def blockRadius (Y Z : Coarse D) : ℝ := D.grid.side * (U).dist Z Y

/-- A bound for the diameter of the action stencil in the radial distance. -/
@[expose] noncomputable def baseRadius : ℝ :=
  4 * (⌈(1 + s) ^ 6⌉₊ : ℝ) + 2 * D.grid.side + s ^ 6

structure AuxGeometry : Prop where
  lawful : D.grid.IsLawful
  coarse : (T).IsCoarse D.grid U
  side : D.grid.side = L
  log : 2 ≤ s

namespace AuxGeometry

variable {D} (h : AuxGeometry D)

omit [NeZero L] in
theorem radius_nonneg : 0 ≤ baseRadius D := by
  unfold baseRadius
  positivity

omit [NeZero L] in
theorem radius_ge_side : (D.grid.side : ℝ) + s ^ 6 ≤ baseRadius D := by
  unfold baseRadius
  linarith [Nat.cast_nonneg (α := ℝ) D.grid.side,
    Nat.cast_nonneg (α := ℝ) ⌈(1 + s) ^ 6⌉₊]

include h in
theorem radius_ge_kinetic : (1 + s) ^ 5 + 2 * D.grid.side ≤ baseRadius D := by
  unfold baseRadius
  have h1 : 1 ≤ 1 + s := by linarith [h.log]
  have hh := (pow_le_pow_right₀ h1 (by decide : 5 ≤ 6)).trans
    (Nat.le_ceil ((1 + s) ^ 6))
  linarith [pow_nonneg (by linarith [h.log] : 0 ≤ s) 6]

private theorem radius_diff (Y Z W : Coarse D) :
    |blockRadius D Y Z - blockRadius D Y W| ≤ (D.grid.side : ℝ) * (U).dist Z W := by
  unfold blockRadius
  apply abs_le.mpr
  have ht := mul_le_mul_of_nonneg_left (dist_triangle U Z W Y)
    (Nat.cast_nonneg (α := ℝ) D.grid.side)
  have ht' := mul_le_mul_of_nonneg_left (dist_triangle U W Z Y)
    (Nat.cast_nonneg (α := ℝ) D.grid.side)
  rw [dist_symm U W Z] at ht'
  constructor <;> linarith

include h in
theorem fine_radius_diff (Y : Coarse D) (x y : Fine D) :
    |blockRadius D Y (D.chart.parent x) - blockRadius D Y (D.chart.parent y)| ≤
      (T).dist x y + 2 * D.grid.side := by
  let P := D.grid.blockPlace ((U).lift (D.chart.parent x))
  let Q := D.grid.blockPlace ((U).lift (D.chart.parent y))
  have hP : (T).placeDist ((T).sitePlace x) P ≤ D.grid.side :=
    place_near_parent h.lawful T U h.coarse x
  have hQ : (T).placeDist ((T).sitePlace y) Q ≤ D.grid.side :=
    place_near_parent h.lawful T U h.coarse y
  have hPQ := placeDist_triangle T P ((T).sitePlace x) Q
  have hxy := placeDist_triangle T ((T).sitePlace x) ((T).sitePlace y) Q
  rw [placeDist_symm T P ((T).sitePlace x)] at hPQ
  rw [site_place_dist] at hxy
  refine (radius_diff Y (D.chart.parent x) (D.chart.parent y)).trans ?_
  rw [← block_place_dist h.lawful T U h.coarse]
  change (T).placeDist P Q ≤ _
  linarith

include h in
theorem parentDist_le_radius (Y : Coarse D) (x : Fine D) :
    (liftAux L D.strength).liftParentDist D.grid 0 x Y ≤
      blockRadius D Y (D.chart.parent x) + D.grid.side := by
  rw [LiftChordProof.parentDist_eq_place _ _ _ h.coarse]
  have ht := placeDist_triangle T ((T).sitePlace x)
    (D.grid.blockPlace ((U).lift (D.chart.parent x))) (D.grid.blockPlace ((U).lift Y))
  rw [block_place_dist h.lawful T U h.coarse] at ht
  have hp : (T).placeDist ((T).sitePlace x)
      (D.grid.blockPlace ((U).lift (D.chart.parent x))) ≤ D.grid.side :=
    place_near_parent h.lawful T U h.coarse x
  exact ht.trans (by unfold blockRadius; linarith)

include h in
theorem radius_le_parentDist (Y : Coarse D) (x : Fine D) :
    blockRadius D Y (D.chart.parent x) ≤
      (liftAux L D.strength).liftParentDist D.grid 0 x Y + D.grid.side := by
  have hh := LiftChordProof.parentDist_lower (liftAux L D.strength) h.lawful 0 h.coarse x Y
  simpa [blockRadius, LiftStepData.chart, mul_comm] using hh

/-- The square action patch has Euclidean radius at most twice its coordinate radius. -/
theorem window_norm {r : ℕ} {z : Lattice} (hz : z ∈ spinWindow 0 r) :
    euclNorm z ≤ 2 * r := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply,
    zero_sub, zero_add] at hz
  have hh (j : Fin 2) : |(z j : ℝ)| ≤ r := by exact_mod_cast abs_le.mpr (hz j)
  rw [euclNorm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hj (j : Fin 2) : (z j : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := sq_le_sq.mpr
    ((hh j).trans_eq (abs_of_nonneg (Nat.cast_nonneg r)).symm)
  nlinarith [hj 0, hj 1]

include h in
theorem patch_radius_diff (Y : Coarse D) (a : Fine D)
    (p k : spinActionPatch (1 + s) 0) :
    |blockRadius D Y (D.chart.parent (a + (T).proj p.val)) -
      blockRadius D Y (D.chart.parent (a + (T).proj k.val))| ≤ baseRadius D := by
  refine (h.fine_radius_diff Y _ _).trans ?_
  have ht : (T).dist (a + (T).proj p.val) (a + (T).proj k.val) ≤
      euclNorm (k.val - p.val) := ObsTorus.dist_le T (by rw [map_sub]; abel)
  have hp := window_norm p.property
  have hk := window_norm k.property
  have hspan := ObsTorus.euclNorm_add_le k.val (-p.val)
  rw [← sub_eq_add_neg, ObsTorus.euclNorm_neg] at hspan
  unfold baseRadius
  linarith [pow_nonneg (by linarith [h.log] : 0 ≤ s) 6]

include h in
theorem kinetic_zero (Y : Coarse D) (x y : Fine D)
    (hd : baseRadius D <
      |blockRadius D Y (D.chart.parent x) - blockRadius D Y (D.chart.parent y)|) :
    D.chart.kinetic x y = 0 := by
  by_contra! hn
  change foldKernel (T).lift (T).proj
    (convKer (spinActionKernel (1 + s) D.form)) x y ≠ 0 at hn
  obtain ⟨z, hz, hne⟩ := ObsEnergy.foldKernel_ne_zero hn
  have hdist : euclNorm (z - (T).lift x) ≤ (1 + s) ^ 5 := by
    change spinActionKernel (1 + s) D.form (z - (T).lift x) ≠ 0 at hne
    by_cases he : z - (T).lift x = 0
    · rw [he]
      simp [euclNorm]
      linarith [pow_nonneg (by linarith [h.log] : 0 ≤ 1 + s) 5]
    · have hm : z - (T).lift x ∈ spinActionSites (1 + s) := by
        by_contra hh
        exact hne (by simp [spinActionKernel, he, hh])
      exact (Finset.mem_filter.mp hm).2
  have ht : (T).dist x y ≤ euclNorm (z - (T).lift x) := by
    apply ObsTorus.dist_le
    rw [map_sub, hz, (T).proj_lift]
  linarith [h.radius_ge_kinetic, h.fine_radius_diff Y x y]

include h in
theorem avg_zero (Y : Coarse D) (x : Fine D) (hne : Y ≠ D.chart.parent x) :
    D.chart.avg Y x = 0 := by
  by_contra! hz
  change foldKernel (U).lift (T).proj D.grid.avg Y x ≠ 0 at hz
  obtain ⟨z, hproj, hne'⟩ := ObsEnergy.foldKernel_ne_zero hz
  have hi : D.grid.index z = (U).lift Y := by
    by_contra hh
    exact hne' (ObsFold.avg_eq_zero_of_index_ne h.lawful hh)
  have hp := DriftHighPrediction.blockOf_project h.lawful h.coarse z
  rw [hproj, hi, (U).proj_lift] at hp
  exact hne hp.symm

include h in
theorem pred_zero (Y : Coarse D) (x : Fine D)
    (hx : baseRadius D < blockRadius D Y (D.chart.parent x)) :
    pred D x Y = 0 := by
  by_contra! hn
  obtain ⟨z, hz, hne⟩ := ObsEnergy.foldKernel_ne_zero hn
  have hd : D.grid.centreDist ((T).lift x) z ≤ s ^ 6 ∨ z = D.grid.index ((T).lift x) := by
    by_contra! hh
    exact hne (by simp [liftTruncatedPred, not_le.mpr hh.1, hh.2])
  have hd' : (liftAux L D.strength).liftParentDist D.grid 0 x Y ≤
      s ^ 6 ∨ (liftAux L D.strength).liftParentDist D.grid 0 x Y ≤ D.grid.side := by
    rcases hd with hd | rfl
    · exact Or.inl ((parentDist_le _ _ _ _ _ z hz).trans hd)
    · exact Or.inr ((parentDist_le _ _ _ _ _ _ hz).trans
        (IndexSpread.proof D.grid h.lawful ((T).lift x) ((T).lift x)).2.1)
  rcases hd' with hd' | hd'
  · linarith [radius_ge_side (D := D), h.radius_le_parentDist Y x]
  · have hside : (D.grid.side : ℝ) ≤ baseRadius D - D.grid.side := by
      unfold baseRadius
      linarith [Nat.cast_nonneg (α := ℝ) ⌈(1 + s) ^ 6⌉₊,
        pow_nonneg (by linarith [h.log] : 0 ≤ s) 6]
    linarith [h.radius_le_parentDist Y x]

end AuxGeometry
end SigmaModel.LiftRange


