module

public import SigmaModel.Proofs.Lift.CopyMatrices.Row
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Translation covariance of the copying majorants

At each level the same terminal translation acts with the accumulated grid scale, L4164.
-/

@[expose] public section

namespace SigmaModel.LiftCopyProof

open scoped Matrix

noncomputable section

variable (X : TorusChain) (L k : ℕ)

/-- Translate a site by a displacement in terminal units. -/
def siteShift (j : ℕ) (z : Lattice) : X.Grp j ≃ X.Grp j :=
  Equiv.addRight ((X.per j).proj (L^(k-j) • z))

/-- The same translation of an oriented edge. -/
def edgeShift (j : ℕ) (z : Lattice) : EdgeOf (X.Grp j) ≃ EdgeOf (X.Grp j) :=
  (siteShift X L k j z).prodCongr (Equiv.refl _)

@[simp] theorem siteShift_apply (j : ℕ) (z : Lattice) (x : X.Grp j) :
    siteShift X L k j z x = x + (X.per j).proj (L^(k-j) • z) := rfl

@[simp] theorem edgeShift_apply (j : ℕ) (z : Lattice) (e : EdgeOf (X.Grp j)) :
    edgeShift X L k j z e = (siteShift X L k j z e.1, e.2) := rfl

variable {X L k} {φ : ℝ → ℝ}

theorem shift_scale {j : ℕ} (hj : j < k) (z : Lattice) :
    L^(k-j) • z = (ordinaryGrid φ L).mat *ᵥ (L^(k-(j+1)) • z) := by
  rw [LiftBandFine.ordinary_mat, show k-j = k-(j+1)+1 by omega, pow_succ', mul_smul]

theorem parent_shift (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k)
    {j : ℕ} (hj : j < k) (z : Lattice) (x : X.Grp j) :
    (X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) (siteShift X L k j z x) =
      siteShift X L k (j+1) z ((X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) x) := by
  let g := ordinaryGrid φ L
  have hg : g.IsLawful := ordinaryGrid_isLawful φ hL
  have hc := hX j hj
  have e : siteShift X L k j z x =
      (X.per j).proj ((X.per j).lift x + g.mat *ᵥ (L^(k-(j+1)) • z)) := by
    rw [siteShift_apply, map_add, (X.per j).proj_lift, shift_scale (φ := φ) hj]
  rw [e, DriftHighPrediction.blockOf_project hg hc, hg.index_add, siteShift_apply, map_add]
  rfl

/-- Read a covariant majorant on the parent of each fine site. -/
def pullParent (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k)
    {j : ℕ} (hj : j < k) {r : ℝ}
    (K : RowBound (siteShift X L k (j+1)) (siteShift X L k k) r) :
    RowBound (siteShift X L k j) (siteShift X L k k) r where
  val x y := K.val ((X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) x) y
  nonneg _ _ := K.nonneg _ _
  row _ := K.row _
  cov z x y := by rw [parent_shift hL hX hj, K.cov]

/-- The site row majorant has a column budget with the full descendant count. -/
theorem site_columns (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k)
    {j : ℕ} (hj : j ≤ k) {r : ℝ}
    (K : RowBound (siteShift X L k j) (siteShift X L k k) r) (y : X.Grp k) :
    ∑ x, K.val x y ≤ (L : ℝ) ^ (2*(k-j)) * r := by
  have hc := LiftBandFine.coarse_pow φ L X hX j (k-j) (by omega)
  have he : j+(k-j) = k := by omega
  have hcp : (X.per j).IsCoarse (ordinaryGrid φ (L^(k-j))) (X.per k) := by
    rw [he] at hc
    exact hc
  have hb := Tools.ordinary_column_sum_le_of_covariant
    (ordinaryGrid_isLawful φ (pow_pos hL _)) hcp K.val K.nonneg
    (fun x y z => by
      simpa only [siteShift_apply, Nat.sub_self, pow_zero, one_nsmul,
        LiftBandFine.ordinary_mat] using K.cov z x y)
    (fun x => ⟨(hasSum_fintype _).summable, by simpa only [tsum_fintype] using K.row x⟩) y
  simpa only [tsum_fintype, Nat.cast_pow, ← pow_mul, Nat.mul_comm (k-j) 2] using hb.2

end
end SigmaModel.LiftCopyProof
