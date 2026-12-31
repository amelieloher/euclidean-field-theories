module

public import SigmaModel.Proofs.Exp.TorusWeights.Region
public import SigmaModel.Proofs.Exp.TorusWeights.Precision
public import SigmaModel.Proofs.Exp.TorusWeights.Window
public import SigmaModel.Proofs.Exp.ReferenceWindows.ReferenceDiagonal

/-! Matching sampling covariances and normalization diagonals (paper L1505, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpReferenceWindows

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)

/-- The scale and kernel conditions used to compare the cut precision. -/
structure PrecisionData (X : StepOn 𝕜 n G G') : Prop where
  scale : (X.g.side : ℝ) + 1 ≤ X.M
  root : ∃ ε : EdgeCoef, X.O.root = edgeKer ε
  avg : X.O.avg = X.g.avg
  absolute : ObsFold.AbsBound X.O.root

include h

theorem RegionLift.fine_diameter {x y : Lattice} (hx : x ∈ Y.sites P) (hy : y ∈ Y.sites P) :
    euclNorm (x - y) ≤ (X.g.side : ℝ) * (w / 2 + 4) := by
  change x ∈ sitesOf Y.g Y.T Y.T' P at hx
  change y ∈ sitesOf Y.g Y.T Y.T' P at hy
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2] at hx hy
  exact h.patch.fine_diameter hx hy

/-- Precision entries agree everywhere in the matched finite fine region. -/
theorem RegionLift.precision_eq (hp : PrecisionData X) {x y : Lattice}
    (hx : x ∈ Y.sites P) (hy : y ∈ Y.sites P) :
    X.prec (X.T.proj x) (X.T.proj y) = Y.prec x y := by
  obtain ⟨ε, hε⟩ := hp.root
  have hcut : (cutRange X.M : ℝ) ≤ X.M := by
    exact_mod_cast (Nat.div_le_self (X.M / 10 ^ 5) 10).trans (Nat.div_le_self X.M (10 ^ 5))
  have hsize : euclNorm (x - y) + (2 * cutRange X.M + 4 * X.g.side + 4 : ℝ) <
      X.g.side * w := by
    linarith [h.fine_diameter hx hy, h.margin, hp.scale, Nat.cast_nonneg (α := ℝ) X.M]
  rw [prec_project X h.patch.grid h.patch.coarse hε hp.avg hp.absolute
    (long_fine h.patch.grid h.patch.coarse h.patch.long) hsize]
  unfold StepOn.prec StepOn.ker
  rw [h.folded.plane.1, h.folded.plane.2, plane_gram]
  rw [show Y.cutO = X.cutO from congrArg StepData.cutO h.folded.data,
    show Y.S = X.S from congrArg StepData.S h.folded.data]

/-- A free-window radius test agrees for corresponding fine-region coordinates. -/
theorem RegionLift.dist_iff {x y : Lattice} (hx : x ∈ Y.sites P) (hy : y ∈ Y.sites P)
    {r : ℝ} (hr : r ≤ X.M) :
    X.T.dist (X.T.proj x) (X.T.proj y) ≤ r ↔ Y.T.dist x y ≤ r := by
  rw [h.folded.plane.1]
  apply dist_test_iff X.T (long_fine h.patch.grid h.patch.coarse h.patch.long)
  linarith [h.fine_diameter hx hy, h.margin, Nat.cast_nonneg (α := ℝ) X.M]

theorem RegionLift.range_eq : Y.range = X.range :=
  congrArg StepData.range h.folded.data

/-- Correspondence of the complete systems of windows on the free coordinates. -/
@[expose] noncomputable def RegionLift.windows (hp : PrecisionData X) :
    WindowCorrespondence (Y.free P m) (X.free P' m') Y.prec Y.T.dist X.prec X.T.dist X.range :=
  ⟨h.freeEquiv, fun x y => by
    have hx := x.property
    have hy := y.property
    simp only [StepOn.free, Finset.mem_filter] at hx hy
    exact h.precision_eq hp hx.1 hy.1,
    fun x y => by
      have hx := x.property
      have hy := y.property
      simp only [StepOn.free, Finset.mem_filter] at hx hy
      exact h.dist_iff hx.1 hy.1 (by exact_mod_cast Nat.div_le_self X.M (10 ^ 5))⟩

theorem RegionLift.windows_equiv (hp : PrecisionData X) :
    (h.windows hp).equiv = h.freeEquiv := rfl

/-- The Gaussian covariance on the full finite free set is exactly the reindexed covariance. -/
theorem RegionLift.cov_eq (hp : PrecisionData X) (x y : Y.free P m) :
    X.matC P' m' (h.freeEquiv x) (h.freeEquiv y) = Y.matC P m x y := by
  let _ : DecidableEq Lattice := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq G := fun a b => Classical.propDecidable (a = b)
  unfold StepOn.matC StepOn.covK
  rw [h.range_eq]
  have hw := (h.windows hp).cov 0 y x
  rw [h.windows_equiv hp] at hw
  exact hw

/-- The window correction to the normalization agrees under projection. -/
theorem RegionLift.nu_eq (hp : PrecisionData X) (x : Y.free P m) :
    X.nu P' m' (h.freeEquiv x) = Y.nu P m x := by
  let _ : DecidableEq Lattice := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq G := fun a b => Classical.propDecidable (a = b)
  unfold StepOn.nu
  rw [h.range_eq]
  congr 1
  have hw := (h.windows hp).log x
  rw [h.windows_equiv hp] at hw
  exact hw

/-- All window resolvents on corresponding free sites agree. -/
theorem RegionLift.covariance_eq (hp : PrecisionData X) (v : ℝ) (x y : Y.free P m) :
    windowCov X.prec X.T.dist (X.free P' m') X.range v (h.freeEquiv x) (h.freeEquiv y) =
      windowCov Y.prec Y.T.dist (Y.free P m) Y.range v x y := by
  rw [h.range_eq]
  have hw := (h.windows hp).cov v y x
  rw [h.windows_equiv hp] at hw
  exact hw

/-- All window defects on corresponding free sites agree. -/
theorem RegionLift.defect_eq (hp : PrecisionData X) (v : ℝ) (x y : Y.free P m) :
    windowDefect X.prec X.T.dist (X.free P' m') X.range v (h.freeEquiv x) (h.freeEquiv y) =
      windowDefect Y.prec Y.T.dist (Y.free P m) Y.range v x y := by
  rw [h.range_eq]
  have hw := (h.windows hp).defect v y x
  rw [h.windows_equiv hp] at hw
  exact hw

/-- The free reference diagonal depends only on the block offset of the common lift. -/
theorem RegionLift.nuFree_eq (hp : PrecisionData X) (x : Lattice) :
    X.nuFree n (X.T.lift (X.T.proj x)) = Y.nuFree n x := by
  obtain ⟨ε, hε⟩ := hp.root
  obtain ⟨Z, hZ⟩ := lift_eq_add_grid h.patch.coarse x
  rw [hZ, nuFree_translate X.toStepData n hε hp.avg]
  exact congrArg (fun D : StepData => D.nuFree n x) h.folded.data.symm

end SigmaModel.TorusWeightsProof

