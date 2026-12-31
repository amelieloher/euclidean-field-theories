module

public import SigmaModel.Proofs.Step.FoldGather.Transport
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Step.BallTransport.Gather
public import SigmaModel.Proofs.Exp.Translation.Geometry
public import SigmaModel.Proofs.Tools.Place.Place

/-! Exact lifting of restored small keys, including the gathered ball (L2108–L2114). -/

public section

namespace SigmaModel.StepRestoration

open Classical FoldGather ExpTranslation

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem plane_ball_eq (M : ℕ) (Y : Lattice) :
    Periods.plane.ball M Y = planeBall Y M := by
  simp [Periods.ball, Periods.plane]

theorem ball_image (M : ℕ) (Y : Lattice) :
    (Periods.plane.ball M Y).image T.proj = T.ball M (T.proj Y) := by
  let a := T.lift (T.proj Y) - Y
  have ha : Y + a = T.lift (T.proj Y) := by dsimp [a]; abel
  have hp : T.proj a = 0 := by simp [a, T.proj_lift]
  rw [plane_ball_eq, Periods.ball, ← ha, planeBall_shift, Finset.image_image]
  simp [Function.comp_def, map_add, hp]

theorem ball_small {w : ℝ} {M : ℕ} (hw : 4 * (M : ℝ) + 4 ≤ w) (Y : Lattice) :
    IsSmallSet w (Periods.plane.ball M Y) := by
  refine ⟨Y, ?_⟩
  intro x hx
  rw [plane_ball_eq] at hx
  have hx' := (Tools.mem_plane_ball Y x M).mp hx
  linarith

theorem anchor_in_ball (M : ℕ) (Y : Lattice) : Y ∈ Periods.plane.ball M Y := by
  rw [plane_ball_eq, Tools.mem_plane_ball]
  simp [euclNorm]

/-- No point of a small anchored key can enter a ball solely through identification of periods. -/
theorem subset_ball_iff {w : ℝ} {M : ℕ} (hw : 4 * (M : ℝ) + 4 ≤ w) (hT : T.Long w)
    {Y : Lattice} {P : Finset Lattice} (hP : IsSmallSet w P) (hY : Y ∈ P) :
    P.image T.proj ⊆ T.ball M (T.proj Y) ↔ P ⊆ Periods.plane.ball M Y := by
  rw [← ball_image T]
  refine ⟨?_, Finset.image_subset_image⟩
  intro h x hx
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
  have hz' : euclNorm (z - Y) ≤ M := by
    rw [plane_ball_eq] at hz
    exact (Tools.mem_plane_ball Y z M).mp hz
  have hdist := ObsLoads.euclNorm_add_le (z - Y) (Y - x)
  rw [show z - Y + (Y - x) = z - x by abel] at hdist
  have hzx : z = x := by
    by_contra hn
    have hl := hT (z - x) (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])
    linarith [small_diameter hP hY hx]
  rwa [hzx] at hz

/-- Folding a translated family reads its exact small lifted key at every configuration. -/
theorem fold_small {𝕜 : Type} [RCLike 𝕜] {n r M : ℕ} {u s N w : ℝ}
    {F : TermFamily 𝕜 n Lattice} (hF : F.IsRegular Periods.plane r M u s N)
    (hc : ∀ a Y P E V, F (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
      F Y P E (fun x => V (x + a)))
    (hw : 2 < w) (hT : T.Long w) {Y : Lattice} {P : Finset Lattice}
    {E : Finset (EdgeOf Lattice)} (hP : IsSmallSet w P) (hY : Y ∈ P)
    (hE : Periods.plane.sites E ⊆ P) (V : Config G n) :
    T.foldTerms F (T.proj Y) (P.image T.proj) (E.image T.projEdge) V =
      F Y P E (fun x => V (T.proj x)) := by
  let a := T.lift (T.proj Y) - Y
  have ha : Y + a = T.lift (T.proj Y) := by dsimp [a]; abel
  have hp : T.proj a = 0 := by simp [a, T.proj_lift]
  let Q := P.image (siteShift a)
  let D := E.image (edgeShift a)
  have hQ : IsSmallSet w Q := by
    obtain ⟨c, hc⟩ := hP
    refine ⟨c + a, ?_⟩
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simpa [Q, siteShift] using hc z hz
  have hqY : T.lift (T.proj Y) ∈ Q := by
    rw [← ha]
    exact Finset.mem_image_of_mem _ hY
  have hD : Periods.plane.sites D ⊆ Q := by
    rw [show D = E.image (edgeShift a) from rfl, sites_shift]
    exact Finset.image_subset_image hE
  have hQp : Q.image T.proj = P.image T.proj := by
    simp only [Q, Finset.image_image, Function.comp_def, siteShift, map_add, hp, add_zero]
  have hDp : D.image T.projEdge = E.image T.projEdge := by
    simp only [D, Finset.image_image, Function.comp_def, Periods.projEdge, map_add, hp, add_zero]
    rfl
  rw [← hQp, ← hDp, fold_eq_small hF hw hT hQ hqY (Finset.Subset.refl _)
    (bonds_of_sites hD), ← ha, hc]
  simp [map_add, hp]

private theorem gather_ball_match {𝕜 : Type} [RCLike 𝕜] {n M : ℕ} {w : ℝ}
    {F : TermFamily 𝕜 n G} {H : TermFamily 𝕜 n Lattice}
    (hw : 4 * (M : ℝ) + 4 ≤ w) (hT : T.Long w)
    (hF : ∀ o P E V, ¬ (o ∈ P ∧ T.sites E ⊆ P) → F o P E V = 0)
    (hH : ∀ o P E V, ¬ (o ∈ P ∧ Periods.plane.sites E ⊆ P) → H o P E V = 0)
    (ha : (⟨0, H, 0⟩ : BulkPart 𝕜 n).Agrees T w F 0) (Y : Lattice) (V : Config G n) :
    F.gather T M (T.proj Y) (T.ball M (T.proj Y)) (T.bondsIn (T.ball M (T.proj Y))) V =
      H.gather Periods.plane M Y (Periods.plane.ball M Y)
        (Periods.plane.bondsIn (Periods.plane.ball M Y)) (fun x => V (T.proj x)) := by
  let B := Periods.plane.ball M Y
  let D := Periods.plane.bondsIn B
  have hB := ball_small hw Y
  have hBi := ball_image T M Y
  have hw' : 2 < w := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hDi : Set.InjOn T.projEdge (D : Set (EdgeOf Lattice)) := by
    intro e he f hf h
    exact edge_inj hi (mem_bonds.mp he).1 (mem_bonds.mp hf).1 h
  have hD : D.image T.projEdge = T.bondsIn (T.ball M (T.proj Y)) :=
    (image_bonds hw' hT hB).trans (congrArg T.bondsIn hBi)
  simp only [TermFamily.gather, Finset.Subset.refl, and_self, ite_true]
  change (∑ P ∈ (T.ball M (T.proj Y)).powerset,
    ∑ E ∈ (T.bondsIn (T.ball M (T.proj Y))).powerset, F (T.proj Y) P E V) =
      ∑ P ∈ B.powerset, ∑ E ∈ D.powerset, H Y P E (fun x => V (T.proj x))
  rw [← hD, ← hBi, Finset.powerset_image, Finset.powerset_image]
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hDi)]
  apply Finset.sum_congr rfl
  intro E hE
  have hP' := Finset.mem_powerset.mp hP
  have hE' := Finset.mem_powerset.mp hE
  by_cases hv : Y ∈ P ∧ Periods.plane.sites E ⊆ P
  · obtain ⟨c, hc⟩ := hB
    exact (ha P E ⟨c, fun x hx => hc x (hP' hx)⟩ hv.2 V).1 Y hv.1
  · rw [hH _ _ _ _ hv, hF]
    intro ht
    apply hv
    constructor
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht.1
      exact (hi (hP' hx) (anchor_in_ball M Y) he) ▸ hx
    · rw [Periods.sites_projEdge_image] at ht
      have hs : Periods.plane.sites E ⊆ B := by
        intro x hx
        simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx
        rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact (mem_bonds.mp (hE' he)).1
        · exact (mem_bonds.mp (hE' he)).2
      exact image_subset_lift hi hs hP' ht.2

/-- Agreement on small keys is preserved by gathering into the standard anchor balls. -/
theorem gather_agrees {𝕜 : Type} [RCLike 𝕜] {n r M : ℕ} {u w : ℝ}
    {F : TermFamily 𝕜 n G} {H : TermFamily 𝕜 n Lattice} (hw : 4 * (M : ℝ) + 4 ≤ w)
    (hT : T.Long w) (hF : F.IsLocal T r u) (hH : H.IsLocal Periods.plane r u)
    (ha : (⟨0, H, 0⟩ : BulkPart 𝕜 n).Agrees T w F 0) :
    (⟨0, H.gather Periods.plane M, 0⟩ : BulkPart 𝕜 n).Agrees T w (F.gather T M) 0 := by
  intro P E hP hE V
  refine ⟨?_, rfl⟩
  intro Y hY
  let B := Periods.plane.ball M Y
  let D := Periods.plane.bondsIn B
  have hBi := ball_image T M Y
  have hB := ball_small hw Y
  have hw' : 2 < w := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hD : D.image T.projEdge = T.bondsIn (T.ball M (T.proj Y)) :=
    (image_bonds hw' hT hB).trans (congrArg T.bondsIn hBi)
  have hp := subset_ball_iff T hw hT hP hY
  by_cases hPB : P ⊆ B
  · have hEB : E ⊆ D := bonds_of_sites (hE.trans hPB)
    have hPi := hp.mpr hPB
    have hEi : E.image T.projEdge ⊆ T.bondsIn (T.ball M (T.proj Y)) := by
      rw [← hD]
      exact Finset.image_subset_image hEB
    have hEqP : P.image T.proj = T.ball M (T.proj Y) ↔ P = B := by
      rw [← hBi]
      exact ⟨fun h => le_antisymm hPB (image_subset_lift hi (Finset.Subset.refl _) hPB h.ge),
        congrArg (Finset.image T.proj)⟩
    have hEqE : E.image T.projEdge = T.bondsIn (T.ball M (T.proj Y)) ↔ E = D := by
      rw [← hD]
      exact ⟨fun h => le_antisymm hEB (image_edge_subset hi (Finset.Subset.refl _) hEB h.ge),
        congrArg (Finset.image T.projEdge)⟩
    by_cases h : P = B ∧ E = D
    · rw [h.1, h.2, hBi, hD]
      apply gather_ball_match T hw hT
        (fun o P E V hn => by
          have hz : F o P E = 0 := by
            by_contra hne
            obtain ⟨ho, he, _⟩ := hF.supp o P E hne
            exact hn ⟨he ho, he⟩
          rw [hz]; rfl)
        (fun o P E V hn => by
          have hz : H o P E = 0 := by
            by_contra hne
            obtain ⟨ho, he, _⟩ := hH.supp o P E hne
            exact hn ⟨he ho, he⟩
          rw [hz]; rfl)
        ha
    · have h' : ¬ (P.image T.proj = T.ball M (T.proj Y) ∧
          E.image T.projEdge = T.bondsIn (T.ball M (T.proj Y))) := by
        simpa only [hEqP, hEqE] using h
      simp [TermFamily.gather, hPB, hEB, hPi, hEi, h, h', B, D]
  · have hPi : ¬ P.image T.proj ⊆ T.ball M (T.proj Y) := fun h => hPB (hp.mp h)
    simpa [TermFamily.gather, hPi, hPB, B] using (ha P E hP hE V).1 Y hY

/-- A periodic pullback reads exactly the projected graph mask. -/
theorem short_image {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (u : ℝ)
    (E : Finset (EdgeOf Lattice)) (V : Config G n) :
    T.short (𝕜 := 𝕜) u (E.image T.projEdge) V =
      Periods.plane.short u E (fun x => V (T.proj x)) := by
  unfold Periods.short
  apply if_congr
  · simp only [Periods.Short, Finset.forall_mem_image, T.diff_pullback]
  · rfl
  · rfl

/-- Changes made by gathering keys use the same finite ball sums on small supports. -/
theorem gatherChange_agrees {𝕜 : Type} [RCLike 𝕜] {n r M : ℕ} {u w : ℝ}
    {F : TermFamily 𝕜 n G} {H : TermFamily 𝕜 n Lattice} (hw : 4 * (M : ℝ) + 4 ≤ w)
    (hT : T.Long w) (hF : F.IsLocal T r u) (hH : H.IsLocal Periods.plane r u)
    (ha : (⟨0, H, 0⟩ : BulkPart 𝕜 n).Agrees T w F 0) {P : Finset Lattice}
    (hP : IsSmallSet w P) {Y : Lattice} (hY : Y ∈ P) (V : Config G n) :
    F.gatherChange T M u (T.proj Y) (P.image T.proj) V =
      H.gatherChange Periods.plane M u Y P (fun x => V (T.proj x)) := by
  let B := Periods.plane.ball M Y
  let D := Periods.plane.bondsIn B
  have hBi := ball_image T M Y
  have hB := ball_small hw Y
  have hw' : 2 < w := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hD : D.image T.projEdge = T.bondsIn (T.ball M (T.proj Y)) :=
    (image_bonds hw' hT hB).trans (congrArg T.bondsIn hBi)
  have hball : P.image T.proj = T.ball M (T.proj Y) ↔ P = B := by
    constructor
    · intro h
      have hsub := (subset_ball_iff T hw hT hP hY).mp h.le
      exact le_antisymm hsub (image_subset_lift hi (Finset.Subset.refl _) hsub
        (hBi.trans h.symm).le)
    · intro h
      rw [h, hBi]
  by_cases h : P = B
  · let F' : TermFamily 𝕜 n G := fun o Q E W =>
      (T.short u (T.bondsIn (T.ball M o)) W - T.short u E W) * F o Q E W
    let H' : TermFamily 𝕜 n Lattice := fun o Q E W =>
      (Periods.plane.short u (Periods.plane.bondsIn (Periods.plane.ball M o)) W -
        Periods.plane.short u E W) * H o Q E W
    have ha' : (⟨0, H', 0⟩ : BulkPart 𝕜 n).Agrees T w F' 0 := by
      intro Q E hs he W
      refine ⟨?_, rfl⟩
      intro o ho
      have hob := ball_image T M o
      have hoD := (image_bonds hw' hT (ball_small hw o)).trans (congrArg T.bondsIn hob)
      change (T.short u (T.bondsIn (T.ball M (T.proj o))) W -
        T.short u (E.image T.projEdge) W) * F (T.proj o) (Q.image T.proj)
          (E.image T.projEdge) W = _
      rw [← hoD, short_image, short_image, (ha Q E hs he W).1 o ho]
    have hF' (o : G) (Q : Finset G) (E : Finset (EdgeOf G)) (W : Config G n)
        (hn : ¬ (o ∈ Q ∧ T.sites E ⊆ Q)) : F' o Q E W = 0 := by
      have hz : F o Q E = 0 := by
        by_contra hne
        obtain ⟨ho, he, _⟩ := hF.supp o Q E hne
        exact hn ⟨he ho, he⟩
      simp [F', hz]
    have hH' (o : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
        (W : Config Lattice n) (hn : ¬ (o ∈ Q ∧ Periods.plane.sites E ⊆ Q)) :
        H' o Q E W = 0 := by
      have hz : H o Q E = 0 := by
        by_contra hne
        obtain ⟨ho, he, _⟩ := hH.supp o Q E hne
        exact hn ⟨he ho, he⟩
      simp [H', hz]
    have hm := gather_ball_match T hw hT hF' hH' ha' Y V
    rw [h, hBi]
    simpa only [TermFamily.gatherChange, TermFamily.gather, Finset.Subset.refl, and_self,
      ite_true, F', H', B] using hm
  · have h' : P.image T.proj ≠ T.ball M (T.proj Y) := fun hp => h (hball.mp hp)
    simp [TermFamily.gatherChange, h, h', B]

end SigmaModel.StepRestoration
