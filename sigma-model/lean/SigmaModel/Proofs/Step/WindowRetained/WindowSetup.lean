module

public import SigmaModel.Proofs.Step.WindowRetained.RetainedRegion
public import SigmaModel.Proofs.Step.WindowRetained.PhysicalProducts
public import SigmaModel.Proofs.Step.WindowRetained.WeightedCoefficients
public import SigmaModel.Proofs.Step.WindowRetained.RegionCard
public import SigmaModel.Proofs.Step.ChangeBounds.GeometryTools

/-! Common finite region and complete Wick carrier for the real-plane
retained calculation, LowWindowRetainedBound, L2012–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory LowExpansionAux

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion (X) Y
local notation "E" => Periods.plane.bondsIn P

theorem gather_subset_window : P ⊆ W := by
  intro x hx
  apply (WindowTail.ball_iff Y x (2*X₀.M'+1)).mpr
  exact ((WindowTail.ball_iff Y x X₀.M').mp hx).trans (by push_cast; linarith)

theorem gather_subset_padding : P ⊆ B :=
  (gather_subset_window X₀ Y).trans (moment_window_subset_padding X Y)

theorem centre_mem_gather : Y ∈ P := by
  apply (WindowTail.ball_iff Y Y X₀.M').mpr
  rw [FormalContraction.plane_dist_eq,sub_self]
  simp [euclNorm]

theorem gather_sites_subset : Periods.plane.sites E ⊆ P := by
  exact ChangeBoundsProof.sites_subset_of_bondsIn Periods.plane (Finset.Subset.refl _)

theorem free_window_subset_padding : (X).free W ∅ ⊆ (X).free B ∅ := by
  intro x hx
  exact mem_filter.mpr ⟨ExpMarginals.sites_mono X (moment_window_subset_padding X Y)
    (mem_filter.mp hx).1,by simp [StepOn.Near,IsNear]⟩

theorem complete_padded_windows {K J₀ : ℝ} {s : ℕ}
    (_hK : 1 ≤ K) (hJ : 100 ≤ J₀) (hX : X₀.IsLarge s J₀) (H : RetainedData n X₀ K) :
    ∀ x ∈ (X).free W ∅, planeBall x (3*(X).range+3) ⊆ (X).free B ∅ := by
  have hM : 0 < X₀.M := by exact_mod_cast (show (0:ℝ) < X₀.M by linarith [hX.range.1])
  have hg := (H.gaussian hM).read
  have hr : 3*((X).range:ℝ)+3 ≤ (X).M/2 := by
    have h := ExpMarginals.range_le X
    change (X₀.range:ℝ) ≤ X₀.M/100000 at h
    change 3*(X₀.range:ℝ)+3 ≤ X₀.M/2
    linarith [hX.range.1]
  exact fun x hx => complete_window_in_wide X rfl hg.grid
    (FormalContraction.plane_coarse X₀.g) hg.side hr W hx

structure WindowSetup (L : Finset (StepLabel Lattice Lattice)) : Prop where
  labels : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ P
  region : PlaneLaws X
  integrability : PhysicalIntegrability X B P Y L
  wick : WindowIntegrability (n := n) X₀ Y B W
  gaussian : ((X).matC B ∅).PosSemidef
  complete : ∀ x ∈ (X).free W ∅, planeBall x (3*(X).range+3) ⊆ (X).free B ∅

theorem setup_window (hP : FormalWindowPolynomial.Stmt) {K J₀ : ℝ} {s : ℕ}
    (hK : 1 ≤ K) (hJ : 100 ≤ J₀) (hX : X₀.IsLarge s J₀)
    (H : RetainedData n X₀ K) (hW : RegionalWickData n X₀) :
    ∃ L, WindowSetup (n := n) X₀ Y L := by
  have hM : 0 < X₀.M := by exact_mod_cast (show (0:ℝ) < X₀.M by linarith [hX.range.1])
  have hG := H.gaussian hM
  have hReg := Orbit.onPlane_zero_regular (𝕜 := ℝ) (n := n) X₀ (r := 8)
    le_rfl hM K true
  have hLaw := H.laws ℝ ⟨0,0,0⟩ 8 0 0 (by
    refine ⟨Or.inr rfl,?_,hReg.small.2,hReg.small'.2⟩
    exact ⟨hReg.smooth,hReg.cover,by intros; simp,by intros; simp,by intros; simp⟩)
  obtain ⟨⟨L,hL⟩⟩ := retained_label_list (n := n) X₀ Y
  have hcomplete := complete_padded_windows (n := n) X₀ Y hK hJ hX H
  have hPSD := hG.psd B
  refine ⟨L,hL,hLaw,?_,weighted_integrability X₀ Y B W hP
    (free_window_subset_padding X₀ Y) hcomplete hPSD hW,hPSD,hcomplete⟩
  exact physical_integrability X B P Y L (gather_subset_padding X₀ Y)
    (centre_mem_gather X₀ Y) rfl (fun a ha => (hL a).mp ha) hLaw hPSD hG.read
    hReg.coarse hReg.smooth hReg.cover

end SigmaModel.WindowRetained
