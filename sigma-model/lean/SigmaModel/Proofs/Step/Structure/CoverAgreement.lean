module

public import SigmaModel.Proofs.Step.Structure.SmoothAgreement
public import SigmaModel.Proofs.Step.Structure.ChangeSupport
public import SigmaModel.Proofs.Step.Structure.ChangeTranslation
public import SigmaModel.Proofs.Step.Structure.JoinTransport

/-! Restored signed-cover agreement on small supports (L2108–L2114, L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical FoldGather ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

/-- The support of a projected small key is connected exactly when its lift is. -/
theorem connected_small_pullback (T : Periods G) {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {P Q : Finset Lattice} (hP : IsSmallSet w P) (hQ : Q ⊆ P)
    (hc : T.Connected (Q.image T.proj)) : Periods.plane.Connected Q := by
  have hi := small_inj (by linarith : 0 < w) hT hP
  intro x hx y hy
  have hl {b : G} (h : Relation.ReflTransGen
      (fun a b => b ∈ Q.image T.proj ∧ T.Adj a b) (T.proj x) b) :
      ∃ z ∈ Q, T.proj z = b ∧
        Relation.ReflTransGen (fun a b => b ∈ Q ∧ Periods.plane.Adj a b) x z := by
    induction h with
    | refl => exact ⟨x, hx, rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨z, hz, he, hp⟩ := ih
      obtain ⟨z', hz', he'⟩ := Finset.mem_image.mp hstep.1
      refine ⟨z', hz', he', hp.tail ⟨hz', ?_⟩⟩
      obtain ⟨μ, hμ | hμ⟩ := hstep.2
      · exact ⟨μ, Or.inl (small_step hw hT hP (hQ hz) (hQ hz') μ
          (he'.trans (hμ.trans (by rw [he]))))⟩
      · exact ⟨μ, Or.inr (small_step hw hT hP (hQ hz') (hQ hz) μ
          (he.trans (hμ.trans (by rw [he']))))⟩
  obtain ⟨z, hz, he, hp⟩ := hl (hc _ (Finset.mem_image_of_mem _ hx)
    _ (Finset.mem_image_of_mem _ hy))
  rwa [hi (hQ hz) (hQ hy) he] at hp

private noncomputable def smallCoverRelabeling (T : Periods G) {w : ℝ} (hw : 2 < w)
    (hT : T.Long w) {P : Finset Lattice} {J : Finset (EdgeOf Lattice)}
    (hP : IsSmallSet w P) (hJ : Periods.plane.sites J ⊆ P) :
    CoverRelabeling (fun p : Restoration.ChangeKey Periods.plane => p.val)
      (fun p : Restoration.ChangeKey T => p.val) P J where
  site := T.proj
  edge := T.projEdge
  change l := ⟨l.val.image T.proj, l.property.1.image _, T.connected_image l.property.2⟩
  site_inj := small_inj (by linarith : 0 < w) hT hP
  edge_inj := fun e he f hf h => edge_inj (small_inj (by linarith : 0 < w) hT hP)
    (mem_bonds.mp (bonds_of_sites hJ he)).1 (mem_bonds.mp (bonds_of_sites hJ hf)).1 h
  supp_inj := Subtype.val_injective
  supp_image _ := rfl
  lift_change := by
    intro l hl
    have hm := Finset.mem_powerset.mpr hl
    rw [Finset.powerset_image] at hm
    obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp hm
    have hQ' := Finset.mem_powerset.mp hQ
    have hne : Q.Nonempty := by
      rw [← Finset.image_nonempty (f := T.proj), he]
      exact l.property.1
    have hc : Periods.plane.Connected Q :=
      connected_small_pullback T hw hT hP hQ' (he ▸ l.property.2)
    exact ⟨⟨Q, hne, hc⟩, hQ', Subtype.ext he⟩

/-- The changes in the exponent agree at any small support. -/
theorem change_agrees [Nonempty (Sph n)] (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') {r : ℕ} {w : ℝ} (hP : Prepared X₀ D X r w)
    (e v : Amb n) (hf : IsFrame e v) {P : Finset Lattice} (hs : IsSmallSet w P)
    (V : Config G' n) :
    let R := X₀.restoration D hf
    R.changeOn X.T' X.smoothOut (P.image X.T'.proj) V =
      R.changeOn Periods.plane R.raw P (fun x => V (X.T'.proj x)) := by
  let R := X₀.restoration D hf
  change R.changeOn X.T' X.smoothOut (P.image X.T'.proj) V =
    R.changeOn Periods.plane R.raw P (fun x => V (X.T'.proj x))
  obtain ⟨⟨N, hc⟩, he, _⟩ := hP.counter e v hf
  have hfold := (FoldTermBound.proof 𝕜 n G' X.T' r R.M R.u 0 N R.counter
    hP.threshold le_rfl hc).1
  have hr := (TermFamily.isRegular_iff _).mp hP.plane.smooth |>.2.1
  have hF := ((TermFamily.isRegular_iff _).mp hP.raw.smooth).2.1.sub
    ((TermFamily.isRegular_iff _).mp hfold).2.1
  have hH := hr.sub ((TermFamily.isRegular_iff _).mp hc).2.1
  have hA := difference_agrees X₀ D X hP e v hf
  have hw' : 2 < w := by linarith [hP.period, Nat.cast_nonneg (α := ℝ) X₀.M']
  have hi := small_inj (by linarith : 0 < w) hP.long hs
  have htrans := restChange_translate R (fun a Y P E V =>
    (hP.raw.cov.translate a Y P E V).1)
  unfold Restoration.changeOn
  rw [foldChanges_plane, Periods.foldTerms_plane]
  rw [Finset.sum_image (fun _ hx _ hy h => hi hx hy h)]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [gatherChange_agrees X.T' (M := R.M) (u := R.u) hP.period hP.long hF hH hA hs hY,
    foldChanges_small X.T' (restChange_support R hr he) htrans hw' hP.long hs hY]
  rfl

/-- All nonzero joined-cover summands at a small support have the same factors on its lift. -/
theorem cover_agrees [Nonempty (Sph n)] (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') {r : ℕ} {w : ℝ} (hP : Prepared X₀ D X r w)
    (e v : Amb n) (hf : IsFrame e v) {P : Finset Lattice} {J : Finset (EdgeOf Lattice)}
    (hs : IsSmallSet w P) (hJ : Periods.plane.sites J ⊆ P) (V : Config G' n) :
    let R := X₀.restoration D hf
    R.coverOn X.T' X.smoothOut X.coverOut (P.image X.T'.proj) (J.image X.T'.projEdge) V =
      R.coverOn Periods.plane R.raw (X₀.onPlane D).coverOut P J (fun x => V (X.T'.proj x)) := by
  let R := X₀.restoration D hf
  have hw' : 2 < w := by linarith [hP.period, Nat.cast_nonneg (α := ℝ) X₀.M']
  let L := smallCoverRelabeling X.T' hw' hP.long hs hJ
  change joinCover X.coverOut (fun p : Restoration.ChangeKey X.T' => p.val)
    (fun p => R.changeOn X.T' X.smoothOut p.val) (P.image L.site) (J.image L.edge) V =
      joinCover (X₀.onPlane D).coverOut (fun p : Restoration.ChangeKey Periods.plane => p.val)
        (fun p => R.changeOn Periods.plane R.raw p.val) P J (fun x => V (L.site x))
  simp only [finset_image_classical]
  apply join_relabel L
  · intro Q E hQ hE
    by_cases hv : Periods.plane.sites E ⊆ Q
    · obtain ⟨c, hc⟩ := hs
      simpa only [finset_image_classical, L, smallCoverRelabeling] using
        (hP.raw.agrees Q E ⟨c, fun x hx => hc x (hQ hx)⟩ hv V).2
    · have hplane : (X₀.onPlane D).coverOut Q E (fun x => V (X.T'.proj x)) = 0 := by
        by_contra hne
        exact hv (hP.plane.cover.active Q E _ hne).2.1
      have htorus : X.coverOut (Q.image X.T'.proj) (E.image X.T'.projEdge) V = 0 := by
        by_contra hne
        have hs' := (hP.raw.cover.active _ _ _ hne).2.1
        rw [Periods.sites_projEdge_image] at hs'
        have hsites : Periods.plane.sites E ⊆ P := by
          intro x hx
          apply hJ
          simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx ⊢
          rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
          · exact Or.inl ⟨e, hE he, rfl⟩
          · exact Or.inr ⟨e, hE he, rfl⟩
        exact hv (image_subset_lift L.site_inj hsites hQ hs')
      simpa only [finset_image_classical, L, smallCoverRelabeling] using htorus.trans hplane.symm
  · intro l hl
    obtain ⟨c, hc⟩ := hs
    exact change_agrees X₀ D X hP e v hf ⟨c, fun x hx => hc x (hl hx)⟩ V

theorem restoredAgreement_cover (hLog : ExpLogDisk.Stmt) (hRaw : RawStructure.Stmt)
    (hE : EnergyTerms.Stmt) (hN : NominalTerms.Stmt) : RestoredAgreement.At true := by
  intro n Cl hn hCl
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine Uniformly.mono (by omega) (prepared hLog hRaw hE hN n Cl hn hCl) ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  dsimp only
  intro P J hs he V
  exact ⟨fun _ _ => rfl, cover_agrees X₀ D X (H 𝕜 G G' D X r δ κ w hO) e v hf hs he V⟩

end SigmaModel.StepRestoration
