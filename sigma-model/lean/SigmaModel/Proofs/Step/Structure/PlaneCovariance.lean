module

public import SigmaModel.Proofs.Step.Structure.PlaneMove
public import SigmaModel.Proofs.Step.Structure.ChangeSupport
public import SigmaModel.Proofs.Step.Structure.JoinTransport
public import SigmaModel.Statements.Step.RestoreAssembly

/-! Gathering and signed-cover joins commute with plane relabeling (L2097–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical StepSymmetry

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : Lattice ≃ Lattice}
    (E : EdgeMove Periods.plane f) {M : ℕ}

theorem gather_move
    (hball : ∀ Y, Periods.plane.ball M (f Y) = (Periods.plane.ball M Y).image f)
    (F : TermFamily 𝕜 n Lattice)
    (hF : ∀ Y P J V, F (f Y) (P.image f) (J.image E.edge) V =
      F Y P J (fun x => V (f x)))
    (Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    F.gather Periods.plane M (f Y) (P.image f) (J.image E.edge) V =
      F.gather Periods.plane M Y P J (fun x => V (f x)) := by
  unfold TermFamily.gather
  simp only [hball, move_bonds E, Finset.image_subset_image_iff f.injective,
    Finset.image_subset_image_iff E.edge.injective, (Finset.image_injective f.injective).eq_iff,
    (Finset.image_injective E.edge.injective).eq_iff]
  split_ifs
  · rw [Finset.powerset_image, Finset.powerset_image, Finset.sum_image (fun _ _ _ _ h =>
      Finset.image_injective f.injective h)]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective E.edge.injective h)]
    exact Finset.sum_congr rfl fun J _ => hF Y Q J V
  · rfl
  · exact hF Y P J V

theorem gatherChange_move
    (hball : ∀ Y, Periods.plane.ball M (f Y) = (Periods.plane.ball M Y).image f)
    (u : ℝ) (F : TermFamily 𝕜 n Lattice)
    (hF : ∀ Y P J V, F (f Y) (P.image f) (J.image E.edge) V =
      F Y P J (fun x => V (f x)))
    (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    F.gatherChange Periods.plane M u (f Y) (P.image f) V =
      F.gatherChange Periods.plane M u Y P (fun x => V (f x)) := by
  unfold TermFamily.gatherChange
  simp only [hball, move_bonds E, (Finset.image_injective f.injective).eq_iff]
  split_ifs
  · rw [Finset.powerset_image, Finset.powerset_image, Finset.sum_image (fun _ _ _ _ h =>
      Finset.image_injective f.injective h)]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective E.edge.injective h)]
    apply Finset.sum_congr rfl
    intro J _
    rw [short_move, short_move, hF]
  · rfl

private noncomputable def planeRelabeling (E' : EdgeMove Periods.plane f)
    (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) :
    CoverRelabeling (fun p : Restoration.ChangeKey Periods.plane => p.val)
      (fun p : Restoration.ChangeKey Periods.plane => p.val) P J := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  let : DecidableEq (EdgeOf Lattice) := Classical.decEq _
  have hconn (Q : Finset Lattice) :
      Periods.plane.Connected (Q.image f) ↔ Periods.plane.Connected Q := by
    simpa only [finset_image_classical] using connected_move E' Q
  refine
    { site := f
      edge := E'.edge
      change := fun l => ⟨l.val.image f, l.property.1.image _, (hconn l.val).mpr l.property.2⟩
      site_inj := f.injective.injOn
      edge_inj := E'.edge.injective.injOn
      supp_inj := Subtype.val_injective
      supp_image := fun _ => rfl
      lift_change := ?_ }
  intro l hl
  have hm := Finset.mem_powerset.mpr hl
  rw [Finset.powerset_image] at hm
  obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp hm
  have hne : Q.Nonempty := by
    rw [← Finset.image_nonempty (f := f), he]
    exact l.property.1
  have hc : Periods.plane.Connected Q := (hconn Q).mp (he ▸ l.property.2)
  exact ⟨⟨Q, hne, hc⟩, Finset.mem_powerset.mp hQ, Subtype.ext he⟩

variable (R : Restoration 𝕜 n)

theorem changeOn_move
    (hF : ∀ Y P J V, (R.raw - R.counter) (f Y) (P.image f) (J.image E.edge) V =
      (R.raw - R.counter) Y P J (fun x => V (f x)))
    (hA : ∀ Y P V, R.restChange (f Y) (P.image f) V = R.restChange Y P (fun x => V (f x)))
    (hb : ∀ Y, Periods.plane.ball R.M (f Y) = (Periods.plane.ball R.M Y).image f)
    (P : Finset Lattice) (V : Config Lattice n) :
    R.changeOn Periods.plane R.raw (P.image f) V =
      R.changeOn Periods.plane R.raw P (fun x => V (f x)) := by
  unfold Restoration.changeOn
  rw [Periods.foldTerms_plane, foldChanges_plane, Finset.sum_image (fun _ _ _ _ h =>
    f.injective h)]
  apply Finset.sum_congr rfl
  intro Y _
  rw [gatherChange_move E hb R.u (R.raw - R.counter) hF, hA]

/-- Smooth and cover covariance follow from the covariance of their primitive families. -/
theorem restoration_move (K : WeightFamily 𝕜 n Lattice)
    (hF : ∀ Y P J V, (R.raw - R.counter) (f Y) (P.image f) (J.image E.edge) V =
      (R.raw - R.counter) Y P J (fun x => V (f x)))
    (hA : ∀ Y P V, R.restChange (f Y) (P.image f) V = R.restChange Y P (fun x => V (f x)))
    (hb : ∀ Y, Periods.plane.ball R.M (f Y) = (Periods.plane.ball R.M Y).image f)
    (hK : ∀ P J V, K (P.image f) (J.image E.edge) V = K P J (fun x => V (f x)))
    (Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.smoothOn Periods.plane R.raw (f Y) (P.image f) (J.image E.edge) V =
      R.smoothOn Periods.plane R.raw Y P J (fun x => V (f x)) ∧
    R.coverOn Periods.plane R.raw K (P.image f) (J.image E.edge) V =
      R.coverOn Periods.plane R.raw K P J (fun x => V (f x)) := by
  refine ⟨?_, ?_⟩
  · unfold Restoration.smoothOn
    rw [Periods.foldTerms_plane]
    exact gather_move E hb (R.raw - R.counter) hF Y P J V
  · let L := planeRelabeling E P J
    unfold Restoration.coverOn
    simp only [finset_image_classical]
    apply join_relabel L
    · intro Q J hQ hJ
      simpa only [finset_image_classical, L, planeRelabeling] using hK Q J V
    · intro l hl
      simpa only [finset_image_classical, L, planeRelabeling] using
        changeOn_move E R hF hA hb l.val V

end SigmaModel.StepRestoration
