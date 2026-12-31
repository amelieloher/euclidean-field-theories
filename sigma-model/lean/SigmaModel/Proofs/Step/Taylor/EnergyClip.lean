module

public import SigmaModel.Proofs.Step.Taylor.ClippedFields
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Step.ChangeBounds.GeometryTools

/-! Locality of each symmetrized energy term in ModelTaylor (L2068–L2074, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical LocSiteSums ChangeBoundsProof

private theorem squareGraph_read {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (f h : EdgeOf Lattice) {γ : Bool × Bool × Bool} (hγ : γ ∈ R.sym) :
    Y + symMap γ (f.1 - Y) ∈ Periods.plane.sites (R.squareGraph Y f h) ∧
    Y + symMap γ (f.1 + unitStep f.2 - Y) ∈ Periods.plane.sites (R.squareGraph Y f h) ∧
    Y + symMap γ (h.1 - Y) ∈ Periods.plane.sites (R.squareGraph Y f h) ∧
    Y + symMap γ (h.1 + unitStep h.2 - Y) ∈ Periods.plane.sites (R.squareGraph Y f h) := by
  let r : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
      (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]
  have hf := LocScore.polyOffsets_mem R.sym r (toPlane Y) hγ 0
  have hh := LocScore.polyOffsets_mem R.sym r (toPlane Y) hγ 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Restoration.squareGraph, Restoration.graph, symMap, toLattice_add,
      toLattice_toPlane, r] using
      LocScore.polyGraphSites_map _ _ hf.1
  · simpa [Restoration.squareGraph, Restoration.graph, symMap, toLattice_add,
      toLattice_toPlane, r] using
      LocScore.polyGraphSites_map _ _ hf.2
  · simpa [Restoration.squareGraph, Restoration.graph, symMap, toLattice_add,
      toLattice_toPlane, r] using
      LocScore.polyGraphSites_map _ _ hh.1
  · simpa [Restoration.squareGraph, Restoration.graph, symMap, toLattice_add,
      toLattice_toPlane, r] using
      LocScore.polyGraphSites_map _ _ hh.2

/-- Each energy atom in the gathered ball has exactly the same value on the clipped field. -/
theorem squareAvg_clip_eq {n : ℕ} (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
    (e f h : EdgeOf Lattice) (V : Config Lattice n)
    (hg : R.squareGraph Y f h ⊆ Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) :
    R.squareAvg Y e f h V = R.squareAvg Y e f h (clipped X Y V) := by
  unfold Restoration.squareAvg
  apply congrArg (fun a : ℝ => a / (R.sym.card : ℝ))
  apply Finset.sum_congr rfl
  intro γ hγ
  obtain ⟨hf₁, hf₂, hh₁, hh₂⟩ := squareGraph_read R Y f h hγ
  have hread (z : Lattice) (hz : z ∈ Periods.plane.sites (R.squareGraph Y f h)) :
      V z = clipped X Y V z :=
    (clipped_eq V (sites_subset_of_bondsIn Periods.plane hg hz)).symm
  have hf : Periods.plane.diff (Restoration.turned γ Y V) f =
      Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) f := by
    change (V (Y + symMap γ (f.1 + unitStep f.2 - Y)) : Amb n) -
      V (Y + symMap γ (f.1 - Y)) =
      (clipped X Y V (Y + symMap γ (f.1 + unitStep f.2 - Y)) : Amb n) -
      clipped X Y V (Y + symMap γ (f.1 - Y))
    rw [hread _ hf₁, hread _ hf₂]
  have hh : Periods.plane.diff (Restoration.turned γ Y V) h =
      Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) h := by
    change (V (Y + symMap γ (h.1 + unitStep h.2 - Y)) : Amb n) -
      V (Y + symMap γ (h.1 - Y)) =
      (clipped X Y V (Y + symMap γ (h.1 + unitStep h.2 - Y)) : Amb n) -
      clipped X Y V (Y + symMap γ (h.1 - Y))
    rw [hread _ hh₁, hread _ hh₂]
  unfold Restoration.squarePart Restoration.rootPart
  rw [hf, hh]
  by_cases he : f = e ∧ h = e
  · have hE : Periods.plane.diff (Restoration.turned γ Y V) e =
        Periods.plane.diff (Restoration.turned γ Y (clipped X Y V)) e := he.1 ▸ hf
    rw [hE]
  · simp [he]

end SigmaModel.ModelTaylorAux


