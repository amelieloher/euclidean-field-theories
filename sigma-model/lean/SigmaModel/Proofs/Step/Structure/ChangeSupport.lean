module

public import SigmaModel.Proofs.Step.Structure.SmallTransport
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry

/-! Anchored connected support of the bulk mask changes (L2121–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical FoldGather ExpTranslation ChangeBoundsProof

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem energyChange_support (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n)
    (h : R.energyChange Y P V ≠ 0) : Y ∈ P ∧ Periods.plane.Connected P := by
  by_contra hn
  apply h
  have hball : Y ∈ Periods.plane.ball R.M Y ∧
      Periods.plane.Connected (Periods.plane.ball R.M Y) := by
    refine ⟨anchor_in_ball R.M Y, ?_⟩
    exact Tools.projected_ball_connected Periods.plane Y R.M
  have hP : P ≠ Periods.plane.ball R.M Y := fun he => hn (he ▸ hball)
  have hQ (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) ≠ P := by
    intro he
    apply hn
    rw [← he]
    refine ⟨Finset.mem_union_left _ hball.1, ?_⟩
    let d : Fin 2 → Site 0 0 × Site 0 0 :=
      ![(toPlane (l.2.1.1 - Y), toPlane (l.2.1.1 + unitStep l.2.1.2 - Y)),
        (toPlane (l.2.2.1 - Y), toPlane (l.2.2.1 + unitStep l.2.2.2 - Y))]
    have hc := LocRegionDifference.connected_union_of_common Periods.plane hball.2
      (graph_connected R Y d) hball.1 (graph_anchor R Y d)
    convert hc using 1
    ext x
    simp only [Finset.mem_union, Restoration.squareGraph, d]
  simp [Restoration.energyChange, hP, hQ]

/-- Every nonzero bulk mask-change key is connected and contains its anchor. -/
theorem restChange_support {r : ℕ} (hr : R.raw.IsLocal Periods.plane r R.u)
    (he : R.energyRaw.IsLocal Periods.plane r R.u)
    (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n)
    (h : R.restChange Y P V ≠ 0) : Y ∈ P ∧ Periods.plane.Connected P := by
  by_contra hn
  apply h
  have hr' (E : Finset (EdgeOf Lattice)) : R.raw Y P E = 0 := by
    by_contra hne
    obtain ⟨ha, hs, hc⟩ := hr.supp Y P E hne
    exact hn ⟨hs ha, hc⟩
  have he' (E : Finset (EdgeOf Lattice)) : R.energyRaw Y P E = 0 := by
    by_contra hne
    obtain ⟨ha, hs, hc⟩ := he.supp Y P E hne
    exact hn ⟨hs ha, hc⟩
  have hchange : R.energyChange Y P V = 0 :=
    by_contra fun hne => hn (energyChange_support R Y P V hne)
  simp [Restoration.restChange, Restoration.testValue, Restoration.slopeRest,
    Restoration.testSlope, hr', he', hchange]

/-- On the plane no other lift contributes to a change key. -/
theorem foldChanges_plane (F : ChangeFamily 𝕜 n Lattice) :
    Periods.plane.foldChanges F = F := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  funext Y P V
  unfold Periods.foldChanges
  have him (Q : Finset Lattice) : Q.image Periods.plane.proj = Q := by simp [Periods.plane]
  rw [tsum_eq_single ⟨P, him P⟩]
  · rfl
  · intro Q hQ
    exact (hQ (Subtype.ext ((him Q.val).symm.trans Q.property))).elim

/-- A folded connected anchored change is exactly its bulk change on a small key. -/
theorem foldChanges_small {G : Type} [AddCommGroup G] (T : Periods G)
    {F : ChangeFamily 𝕜 n Lattice}
    (hsupp : ∀ Y P V, F Y P V ≠ 0 → Y ∈ P ∧ Periods.plane.Connected P)
    (hcov : ∀ a Y P V, F (Y+a) (P.image (siteShift a)) V = F Y P (fun x => V (x+a)))
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {Y : Lattice} {P : Finset Lattice}
    (hP : IsSmallSet w P) (hY : Y ∈ P) (V : Config G n) :
    T.foldChanges F (T.proj Y) (P.image T.proj) V = F Y P (fun x => V (T.proj x)) := by
  let a := T.lift (T.proj Y) - Y
  have ha : Y + a = T.lift (T.proj Y) := by dsimp [a]; abel
  have hp : T.proj a = 0 := by simp [a, T.proj_lift]
  let Q := P.image (siteShift a)
  have hQ : IsSmallSet w Q := by
    obtain ⟨c, hc⟩ := hP
    refine ⟨c+a, ?_⟩
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simpa [Q, siteShift] using hc z hz
  have hqY : T.lift (T.proj Y) ∈ Q := by
    rw [← ha]
    exact Finset.mem_image_of_mem _ hY
  have hQp : Q.image T.proj = P.image T.proj := by
    simp only [Q, Finset.image_image, Function.comp_def, siteShift, map_add, hp, add_zero]
  unfold Periods.foldChanges
  rw [tsum_eq_single ⟨Q, hQp⟩]
  · change F (T.lift (T.proj Y)) Q (fun x => V (T.proj x)) = _
    rw [← ha, show Q = P.image (siteShift a) from rfl, hcov]
    simp only [map_add, hp, add_zero]
  · intro q hq
    by_contra hn
    obtain ⟨hy, hc⟩ := hsupp _ _ _ hn
    have hsub := lift_subset hw hT hQ hqY hy hc (q.property.trans hQp.symm).le
    have hi := small_inj (by linarith : 0 < w) hT hQ
    have hqeq : q.val = Q := le_antisymm hsub
      (image_subset_lift hi (Finset.Subset.refl _) hsub (hQp.trans q.property.symm).le)
    exact hq (Subtype.ext hqeq)

end SigmaModel.StepRestoration
