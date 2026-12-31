module

public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.CentreMean.Geometry
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Exp.FarPrediction.LocalDomain
public import SigmaModel.Proofs.Step.LowExpansion.BallChord
public import SigmaModel.Proofs.Exp.Translation.RegionGeometry

/-! Plane windows and their inner readout regions (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean

theorem plane_wide_single (g : StepGrid) (M : ℕ) (a : ℝ) (o : Lattice) :
    wide g Periods.plane M a {o} = planeBall o (a * M / g.side + 3) := by
  simp [wide, Periods.plane]

theorem wide_inside_ball (g : StepGrid) (M M' : ℕ) (a : ℝ) (o : Lattice)
    (h : a * M / g.side + 3 ≤ M') :
    wide g Periods.plane M a {o} ⊆ Periods.plane.ball M' o := by
  rw [plane_wide_single]
  have he : Periods.plane.ball M' o = planeBall o M' := by simp [Periods.ball, Periods.plane]
  rw [he]
  intro z hz
  exact (Tools.mem_plane_ball _ _ _).mpr (((Tools.mem_plane_ball _ _ _).mp hz).trans h)

theorem wide21_inside_ball (g : StepGrid) (M M' : ℕ) (o : Lattice)
    (hg : 100 ≤ g.side) (hM : 100 ≤ M') (hr : (M : ℝ) ≤ 2*M') :
    wide g Periods.plane M 21 {o} ⊆ Periods.plane.ball M' o := by
  apply wide_inside_ball
  have hg' : (100 : ℝ) ≤ g.side := by exact_mod_cast hg
  have hM' : (100 : ℝ) ≤ M' := by exact_mod_cast hM
  have hd : (0 : ℝ) < g.side := by linarith
  rw [← le_sub_iff_add_le, div_le_iff₀ hd]
  have hmul := mul_le_mul_of_nonneg_left hg' (show 0 ≤ (M' : ℝ)-3 by linarith)
  nlinarith only [hr,hM',hmul]

theorem wide_parent_inner (X₀ : StepData) (o : Lattice)
    (hg : X₀.g.IsLawful) (hs : 1000 * ((X₀.g.side : ℝ)+2) ≤ X₀.M)
    (x : Lattice)
    (hx : PlaceWithin Periods.plane (X₀.M/2 : ℝ)
      (X₀.g.blockPlace o) (Periods.plane.sitePlace x)) :
    wide X₀.g Periods.plane X₀.M 1 {X₀.g.index x} ⊆
      wide X₀.g Periods.plane X₀.M 2 {o} := by
  have hc := FormalContraction.plane_coarse X₀.g
  have hp := site_parent_within (T := Periods.plane) (T' := Periods.plane) hg hc x
  have hp' : PlaceWithin Periods.plane (X₀.M : ℝ)
      (X₀.g.blockPlace o) (X₀.g.blockPlace (X₀.g.index x)) := by
    exact (hx.trans hp).mono (by linarith)
  intro z hz
  have h := (Tools.wide_mem_iff hg hc X₀.M 1 {X₀.g.index x} z).mp hz
  obtain ⟨y, hy, hzy⟩ := h
  rw [Finset.mem_singleton.mp hy] at hzy
  apply (Tools.wide_mem_iff hg hc X₀.M 2 {o} z).mpr
  refine ⟨o, Finset.mem_singleton_self _, ?_⟩
  change Periods.plane.placeDist (X₀.g.blockPlace (X₀.g.index x))
    (X₀.g.blockPlace z) ≤ 1 * X₀.M + 3 * X₀.g.side at hzy
  change Periods.plane.placeDist (X₀.g.blockPlace o) (X₀.g.blockPlace z) ≤ _
  rw [ExpTranslation.plane_placeDist] at hzy
  have hh := (hp'.trans (PlaceWithin.of_plane (T := Periods.plane) hzy)).dist_le
  linarith

end SigmaModel.LowExpansionAux
