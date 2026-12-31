module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.SquareNormal.Geometry
public import SigmaModel.Proofs.Exp.LocalTerms.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! LowWindowTailBound: buffer of the prescribed window at L2057–L2060. -/

public section

namespace SigmaModel.WindowTail

open Classical
open scoped Matrix

theorem plane_coarse (g : StepGrid) : Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
  constructor
  · intro h
    exact ⟨0, rfl, by simp [h]⟩
  · rintro ⟨Y, rfl, h⟩
    simpa using h

theorem ball_iff (Y Z : Lattice) (R : ℕ) :
    Z ∈ Periods.plane.ball R Y ↔ Periods.plane.dist Y Z ≤ R := by
  have hz : ∀ z : {z : Lattice // Periods.plane.proj z = Z - Y},
      euclNorm z = euclNorm (Z - Y) := fun z => congrArg euclNorm z.2
  have : Nonempty {z : Lattice // Periods.plane.proj z = Z - Y} := ⟨⟨Z - Y, rfl⟩⟩
  have hd : Periods.plane.dist Y Z = euclNorm (Z - Y) := by
    rw [Periods.dist, iInf_congr hz, ciInf_const]
  rw [hd]
  simpa [Periods.ball, Periods.plane] using ExpLocalTerms.mem_ball_iff Y Z (R : ℝ)

theorem near_mem_window (X : StepData) {Y Z : Lattice}
    (h : Periods.plane.dist Y Z ≤ X.M') :
    Z ∈ lowMomentWindow X Y := by
  apply (ball_iff Y Z _).mpr
  push_cast
  linarith

theorem noise_window_buffer {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) (hg : X.g.IsLawful)
    (hM : (2 : ℝ) ≤ X.M') {Y Z x : Lattice}
    (hnear : Periods.plane.dist Y Z ≤ X.M')
    (hx : x ∉ (X.onPlane D).free (lowMomentWindow X Y) ∅) :
    (X.M' : ℝ) / 2 ≤
      Periods.plane.dist (Periods.plane.blockBase X.g Periods.plane Z) x := by
  let T := Periods.plane
  let W := T.blockOf X.g T x
  have hc := plane_coarse X.g
  have hw : W ∉ lowMomentWindow X Y := by
    intro h
    apply hx
    change x ∈ (sitesOf X.g T T (lowMomentWindow X Y)).filter _
    apply Finset.mem_filter.mpr
    refine ⟨(Tools.mem_sites_iff hg hc _ _).mpr h, ?_⟩
    simp [StepOn.Near, IsNear]
  have hw' := lt_of_not_ge ((ball_iff Y W (2 * X.M' + 1)).not.mp hw)
  push_cast at hw'
  have hd : (X.M' : ℝ) - 1 ≤ T.dist Z W - 2 := by
    have h := Tools.dist_triangle T Y Z W
    linarith
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hbase := SquareNormal.coarse_dist_le hg hc Z W
  have ht := Tools.dist_triangle T
    (T.blockBase X.g T Z) x (T.blockBase X.g T W)
  rw [Tools.dist_symm T x (T.blockBase X.g T W)] at ht
  have hparent := SquareNormal.parent_base_dist hg hc x
  change T.dist (T.blockBase X.g T W) x ≤ _ at hparent
  have hb : (X.g.side : ℝ) * (T.dist Z W - 2) ≤
      T.dist (T.blockBase X.g T Z) x := by
    nlinarith only [hbase, ht, hparent]
  exact (by nlinarith only [hM, hd] : (X.M' : ℝ) / 2 ≤ T.dist Z W - 2)
    |>.trans ((le_mul_of_one_le_left (by linarith) hside).trans hb)

end SigmaModel.WindowTail
