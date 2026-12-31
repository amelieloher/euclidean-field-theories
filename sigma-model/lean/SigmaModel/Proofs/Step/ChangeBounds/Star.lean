module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Unit bonds in the restoration graphs (L2070, L2121). -/

public section

namespace SigmaModel.ChangeBudget

open Classical
open LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem star_subset_graph (Y : Lattice) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    R.star Y ⊆ R.graph Y r := by
  apply Finset.image_subset_image
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, _, _⟩ := Finset.mem_biUnion.mp hg
    exact Fin.elim0 j
  · exact Finset.mem_union_right _ he

theorem star_units (Y : Lattice) (μ : Fin 2) :
    (Y, μ) ∈ R.star Y ∧ (Y - unitStep μ, μ) ∈ R.star Y := by
  constructor
  · refine Finset.mem_image.mpr ⟨(toPlane Y, μ), ?_, by simp [toLattice_toPlane]⟩
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨μ, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
    fin_cases μ
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(0,0), ?_, ?_⟩
      · decide
      · simp
        rfl
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(0,0), ?_, ?_⟩
      · decide
      · simp
        rfl
  · refine Finset.mem_image.mpr ⟨(toPlane Y - step 0 0 μ, μ), ?_, ?_⟩
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨μ, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
      fin_cases μ
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨(-1,0), ?_, ?_⟩
        · decide
        · change (toPlane Y + ((-1,0) : Site 0 0), (0 : Fin 2)) = _
          rw [sub_eq_add_neg]
          rfl
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(0,-1), ?_, ?_⟩
        · decide
        · change (toPlane Y + ((0,-1) : Site 0 0), (1 : Fin 2)) = _
          rw [sub_eq_add_neg]
          rfl
    · congr 1
      have h := toLattice_add (toPlane Y - step 0 0 μ) (step 0 0 μ)
      rw [sub_add_cancel, toLattice_toPlane, toLattice_step] at h
      exact eq_sub_of_add_eq h.symm

theorem energyRaw_units (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (hne : R.energyRaw Y P E ≠ 0) (μ : Fin 2) :
    (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E := by
  by_contra h
  apply hne
  funext V
  unfold Restoration.energyRaw
  have hz (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      (if Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E then
        R.squareAvg Y l.1 l.2.1 l.2.2 V else 0) = 0 := by
    split
    · rename_i hE
      exfalso
      apply h
      rw [← hE.2]
      exact ⟨star_subset_graph R Y _ (star_units R Y μ).1,
        star_subset_graph R Y _ (star_units R Y μ).2⟩
    · rfl
  simp only [hz, tsum_zero, RCLike.ofReal_zero, Pi.zero_apply]

end SigmaModel.ChangeBudget
