module

public import SigmaModel.Proofs.Step.WindowRetained.CompleteWindow
public import SigmaModel.Proofs.Exp.Region.Geometry
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! The common finite Gaussian region has polynomial size and contains all complete
retained covariance windows (L2040–L2048). -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n Lattice Lattice)

/-- Pad the prescribed window by one incoming range. -/
@[expose] noncomputable def paddedRegion (Y : Lattice) : Finset Lattice :=
  wide X.g Periods.plane X.M 1 (lowMomentWindow X.toStepData Y)

theorem moment_window_subset_padding (Y : Lattice) :
    lowMomentWindow X.toStepData Y ⊆ paddedRegion X Y :=
  IntegralBase.wide_place_subset X.g Periods.plane X.M (by norm_num) _

/-- Every padded block has distance bounded by a fixed multiple of the incoming scale. -/
theorem padded_region_dist (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hM : 1 ≤ X.M) (hMM' : X.M' ≤ X.M) (Y : Lattice)
    (z : Lattice) (hz : z ∈ paddedRegion X Y) :
    Periods.plane.dist Y z ≤ 7 * (X.M : ℝ) := by
  have hz' : z ∈ wide X.g X.T' X.M 1 (lowMomentWindow X.toStepData Y) := by
    rw [hT]
    exact hz
  obtain ⟨y,hy,hd⟩ := ExpRegion.wide_dist X hz' hg
  rw [hT] at hd
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hdy : Periods.plane.dist Y y ≤ 2 * (X.M' : ℝ) + 1 := by
    have h := (WindowTail.ball_iff Y y (2 * X.M' + 1)).mp hy
    exact_mod_cast h
  have hd' : Periods.plane.dist y z ≤ X.M + 3 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hside)
    calc
      _ ≤ (X.M : ℝ) + 3 * X.g.side := by simpa using hd
      _ ≤ X.g.side * ((X.M : ℝ) + 3) := by nlinarith [Nat.cast_nonneg (α := ℝ) X.M]
  have htri := Tools.dist_triangle Periods.plane Y y z
  have hm : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
  have hm' : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hMM'
  linarith

/-- The padded region is contained in a ball of radius seven times M. -/
theorem padded_subset_ball (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hM : 1 ≤ X.M) (hMM' : X.M' ≤ X.M) (Y : Lattice) :
    paddedRegion X Y ⊆ Periods.plane.ball (7 * X.M) Y := by
  intro z hz
  apply (WindowTail.ball_iff Y z (7 * X.M)).mpr
  exact_mod_cast padded_region_dist X hT hg hM hMM' Y z hz

end SigmaModel.WindowRetained
