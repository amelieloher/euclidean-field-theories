module

public import SigmaModel.Proofs.Exp.Agreement.Background

/-! The bounded correction keys and marked members of a cover (L1714–L1719). -/

@[expose] public section

open scoped Classical

namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

abbrev BoundedCorr {Y : Type} [AddCommGroup Y] (T : Periods Y) (P : Finset Y) :=
  {l : Selections.CorrKey Y // l.1 ⊆ P ∧ T.sites l.2 ⊆ l.1}

theorem sites_subset_iff {Y : Type} [AddCommGroup Y] (T : Periods Y)
    (E : Finset (EdgeOf Y)) (Q : Finset Y) :
    T.sites E ⊆ Q ↔ E ⊆ T.bondsIn Q := by
  classical
  constructor
  · intro h e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨h (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)), Finset.mem_univ _⟩,
      h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  · intro h x hx
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp (h he)).1).1
    · exact (Finset.mem_filter.mp (h he)).2

theorem sites_project (T : Periods G') (E : Finset (EdgeOf Lattice)) :
    T.sites (E.image T.projEdge) = (Periods.plane.sites E).image T.proj := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  simp only [Periods.sites, Finset.image_union, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro e _
  simp [Periods.tip, Periods.projEdge, Periods.step, Periods.plane]

variable {X : StepOn 𝕜 n G G'} {B : StepOn 𝕜 n Lattice Lattice} {P : Finset Lattice}
  (h : LocalLift X B P)

/-- Projection of a correction key, retaining its support and graph. -/
noncomputable def projectCorrKey (T : Periods G') (l : Selections.CorrKey Lattice) :
    Selections.CorrKey G' := (l.1.image T.proj, l.2.image T.projEdge)

/-- Projection of a correction key contained in the common support. -/
noncomputable def mapCorr (l : BoundedCorr B.T' P) :
    BoundedCorr X.T' (P.image X.T'.proj) :=
  ⟨projectCorrKey X.T' l.val, Finset.image_subset_image l.property.1, by
    change X.T'.sites (l.val.2.image X.T'.projEdge) ⊆ l.val.1.image X.T'.proj
    rw [sites_project, ← h.plane.2]
    exact Finset.image_subset_image l.property.2⟩

noncomputable def LocalLift.corrEquiv :
    BoundedCorr B.T' P ≃ BoundedCorr X.T' (P.image X.T'.proj) :=
  Equiv.ofBijective (mapCorr h) ⟨by
    let _ : DecidableEq Lattice := Classical.decEq _
    classical
    intro a b he
    apply Subtype.ext
    have h' : projectCorrKey X.T' a.val = projectCorrKey X.T' b.val := congrArg Subtype.val he
    apply Prod.ext
    · exact finset_image_eq h.inj a.property.1 b.property.1 (congrArg Prod.fst h')
    · have hi : Set.InjOn X.T'.projEdge {e : EdgeOf Lattice | e.1 ∈ P} :=
        fun e he f hf heq => Prod.ext (h.inj he hf (congrArg Prod.fst heq))
          (congrArg (fun e : EdgeOf G' => e.2) heq)
      apply finset_image_eq hi _ _ (congrArg Prod.snd h')
      · intro e he
        exact a.property.1 (a.property.2 (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ he)))
      · intro e he
        exact b.property.1 (b.property.2 (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ he))), by
    intro l
    let _ : DecidableEq Lattice := Classical.decEq _
    classical
    let Q := P.filter fun y => X.T'.proj y ∈ l.val.1
    have hQ : Q ⊆ P := Finset.filter_subset _ _
    have hp : Q.image X.T'.proj = l.val.1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hz).2
      · intro hy
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (l.property.1 hy)
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, he ▸ hy⟩, he⟩
    let E := (B.T'.bondsIn Q).filter fun e => X.T'.projEdge e ∈ l.val.2
    have hE : E ⊆ B.T'.bondsIn Q := Finset.filter_subset _ _
    have he : E.image X.T'.projEdge = l.val.2 := by
      ext f
      constructor
      · intro hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
        exact (Finset.mem_filter.mp he).2
      · intro hf
        have hm := (sites_subset_iff _ _ _).mp l.property.2 hf
        rw [← hp, h.bonds hQ] at hm
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heq ▸ hf⟩, heq⟩
    refine ⟨⟨(Q,E), hQ, (sites_subset_iff _ _ _).mpr hE⟩, Subtype.ext ?_⟩
    exact Prod.ext hp he⟩

theorem LocalLift.corr (l : BoundedCorr B.T' P) (V : Config G' n) :
    X.selections.corr X.T' X.u' (h.corrEquiv l).val V =
      B.selections.corr B.T' B.u' l.val (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hguard : X.T'.Short X.u' (l.val.2.image X.T'.projEdge) V ↔
      B.T'.Short B.u' l.val.2 (fun x => V (X.T'.proj x)) := by
    unfold Periods.Short
    simp only [h.threshold, h.plane.2, Finset.forall_mem_image, Periods.diff_periodic]
  unfold Selections.corr
  change NormedSpace.exp (if X.T'.Short X.u' (l.val.2.image X.T'.projEdge) V then
    ∑ o ∈ l.val.1.image X.T'.proj,
      X.smoothOut o (l.val.1.image X.T'.proj) (l.val.2.image X.T'.projEdge) V else 0) - 1 = _
  rw [hguard]
  split_ifs
  · rw [Finset.sum_image (h.inj.mono l.property.1)]
    congr 2
    exact Finset.sum_congr rfl fun o ho => h.smoothOut l.property.1 l.property.2
      (l.property.1 ho) V
  · rfl

theorem LocalLift.member (C : BoundedSelection B.selections P) (V : Config G' n) :
    X.selections.member X.T' X.u' (h.equiv C).val V =
      B.selections.member B.T' B.u' C.val (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have ht : X.selections.test X.T' X.u' V (h.equiv C).val ↔
      B.selections.test B.T' B.u' (fun x => V (X.T'.proj x)) C.val := by
    unfold Selections.test
    rw [h.graph C, h.outs C, h.threshold, h.plane.2]
    simp only [Finset.forall_mem_image, Periods.diff_periodic]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    apply imp_congr_right
    intro _
    have hX := (SelectionTests.proof 𝕜 n Lattice Lattice B).2.2.1
    have hs : ∀ f ∈ B.selections.outsOf C.val, f.1 ∈ P := by
      intro f hf
      obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp hf
      exact C.property.2 (Finset.mem_biUnion.mpr ⟨l, hl,
        (Finset.mem_filter.mp (hX l he)).1 |> Finset.mem_product.mp |>.1⟩)
    have hE : e.1 ∈ P := C.property.2 (graph_sites_subset _ Periods.plane _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
    constructor
    · intro hm
      obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp hm
      have hfe : f = e := Prod.ext (h.inj (hs f hf) hE (congrArg Prod.fst heq))
        (congrArg (fun e : EdgeOf G' => e.2) heq)
      exact hfe ▸ hf
    · exact Finset.mem_image_of_mem _
  unfold Selections.member
  rw [ht, h.weight C V]

theorem corr_zero_of_bad_key {Y Λ : Type} [AddCommGroup Y]
    (S : Selections 𝕜 n Y Λ) (T : Periods Y) (u : ℝ) (l : Selections.CorrKey Y)
    (V : Config Y n) (hl : ¬ T.sites l.2 ⊆ l.1) : S.corr T u l V = 0 := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hs : ∀ o, S.smoothOut T u o l.1 l.2 V = 0 := by
    intro o
    have hz : ∀ c, S.smoothSummand T (fun _ => True) o l.1 l.2 c V = 0 := by
      intro c
      unfold Selections.smoothSummand
      rw [ite_eq_right]
      intro hc
      have hsub := tuple_graph_sites_subset S T c
      rw [hc.2.2.1, hc.2.2.2] at hsub
      exact hl hsub
    simp [Selections.smoothOut, Selections.smoothPart, hz]
  simp [Selections.corr, hs]

end SigmaModel.OutputAgreement
