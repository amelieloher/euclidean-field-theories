module

public import SigmaModel.Proofs.Exp.TorusGeometry.Places
public import SigmaModel.Proofs.Exp.TorusGeometry.Wide
public import SigmaModel.Statements.Exp.Bulk

/-! # Geometry of small selections (L1049–L1055, L1471–L1477, L1752, L2112). -/

public section

open scoped Classical

namespace SigmaModel.TorusGeometry

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {B : StepOn 𝕜 n Lattice Lattice} {X : StepOn 𝕜 n G G'}

/-- The step data relevant to projection geometry. -/
structure FoldGeometry (B : StepOn 𝕜 n Lattice Lattice) (X : StepOn 𝕜 n G G') : Prop where
  data : B.toStepData = X.toStepData
  fine : B.T = Periods.plane
  coarse : B.T' = Periods.plane
  grid : X.g.IsLawful
  periods : X.T.IsCoarse X.g X.T'

theorem FoldGeometry.grid_eq (h : FoldGeometry B X) : B.g = X.g :=
  congrArg StepData.g h.data

theorem FoldGeometry.M_eq (h : FoldGeometry B X) : B.M = X.M :=
  congrArg StepData.M h.data

theorem FoldGeometry.project_incidence (h : FoldGeometry B X) (A : Set Lattice)
    (Q : Set Lattice) : Incidence B X X.T.proj X.T'.proj A Q := by
  constructor
  · intro x _
    rw [h.fine, h.coarse, h.grid_eq]
    exact Tools.blockOf_proj h.grid h.periods x
  · intro e _ _
    rw [h.fine]
    simp [edgeMap, Periods.tip, Periods.step, Periods.plane]
  · intro e _ _
    rw [h.coarse]
    simp [edgeMap, Periods.tip, Periods.step, Periods.plane]

theorem FoldGeometry.lift_incidence (h : FoldGeometry B X) {P : Finset Lattice}
    (hp : Patch X.g X.T X.T' P) :
    Incidence X B (fineLift X.g X.T X.T' P) (coarseLift X.T' P)
      {x | X.T.blockOf X.g X.T' x ∈ P.image X.T'.proj} (P.image X.T'.proj : Set G') := by
  constructor
  · intro x _
    rw [h.fine, h.coarse, h.grid_eq]
    exact hp.fineLift_index x
  · intro e he ht
    rw [h.fine]
    exact hp.fineLift_step e.1 e.2 he ht
  · intro e he ht
    rw [h.coarse]
    exact hp.coarseLift_step e.1 e.2 he ht

theorem place_subset_support {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (l : StepLabel G G') : X.place l ⊆ X.supp l := by
  unfold StepOn.supp
  apply subset_wide
  split_ifs <;> norm_num

theorem supp_subset_union {α β : Type} (s : α → Finset β) {C : Finset α}
    {l : α} (hl : l ∈ C) : s l ⊆ supportUnion s C :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨l, hl, hx⟩

theorem FoldGeometry.project_support (h : FoldGeometry B X) {l : StepLabel Lattice Lattice}
    (ho : OldOK B l) :
    X.supp (projLabel X.T X.T' l) = (B.supp l).image X.T'.proj := by
  change X.supp (labelMap X.T.proj X.T'.proj l) = _
  have hfit : Fits B.T B.T' (Set.univ) (Set.univ) l := by
    cases l <;> simp [Fits]
    rename_i a
    cases a <;> simp
  have he := place_map (h.project_incidence Set.univ Set.univ) hfit ho
  unfold StepOn.supp
  rw [propext (map_isMark l), he, h.grid_eq, h.M_eq, h.coarse]
  exact wide_image _ _ _ _

theorem FoldGeometry.forward (h : FoldGeometry B X) {P : Finset Lattice}
    (hp : Patch X.g X.T X.T' P) {C : Finset (StepLabel Lattice Lattice)}
    (hc : B.ValidSel C) (hs : supportUnion B.supp C ⊆ P) :
    X.ValidSel (C.image (projLabel X.T X.T')) ∧ Set.InjOn (projLabel X.T X.T') C ∧
      (∀ l ∈ C, X.supp (projLabel X.T X.T' l) = (B.supp l).image X.T'.proj ∧
        ∀ o ∈ P, X.anchor (projLabel X.T X.T' l) (X.T'.proj o) = B.anchor l o) := by
  let A : Set Lattice := {x | B.T.blockOf B.g B.T' x ∈ P}
  have hplace (l : StepLabel Lattice Lattice) (hl : l ∈ C) : B.place l ⊆ P :=
    (place_subset_support B l).trans ((supp_subset_union B.supp hl).trans hs)
  have hfit l hl : Fits B.T B.T' A (P : Set Lattice) l :=
    fits_of_place (oldOK_of_valid hc hl) (hplace l hl)
  have hf : Set.InjOn X.T.proj A := by
    dsimp only [A]
    rw [h.fine, h.coarse, h.grid_eq]
    exact hp.fine_inj
  have hi := h.project_incidence A (P : Set Lattice)
  change X.ValidSel (C.image (labelMap X.T.proj X.T'.proj)) ∧
    Set.InjOn (labelMap X.T.proj X.T'.proj) C ∧ _
  refine ⟨valid_image hc hfit hf hp.coarse_inj hi.fineTip, ?_, ?_⟩
  · intro a ha b hb he
    exact labelMap_inj hf hp.coarse_inj
      (T := B.T) (U := B.T') (hfit a ha) (hfit b hb) he
  · intro l hl
    exact ⟨h.project_support (oldOK_of_valid hc hl), fun o ho =>
      anchor_map hi hp.coarse_inj (hfit l hl) (oldOK_of_valid hc hl) (hplace l hl) ho⟩

theorem supportUnion_image {α β γ δ : Type} {s : α → Finset γ} {t : β → Finset δ}
    {C : Finset α} {f : α → β} {q : γ → δ}
    (h : ∀ l ∈ C, t (f l) = (s l).image q) :
    supportUnion t (C.image f) = (supportUnion s C).image q := by
  ext y
  simp only [supportUnion, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, hy⟩
    rw [h a ha] at hy
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
    exact ⟨z, ⟨a, ha, hz⟩, he⟩
  · rintro ⟨z, ⟨a, ha, hz⟩, he⟩
    refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
    rw [h a ha]
    exact Finset.mem_image.mpr ⟨z, hz, he⟩

theorem FoldGeometry.lift_support (h : FoldGeometry B X) {P : Finset Lattice}
    (hp : Patch X.g X.T X.T' P) {l : StepLabel G G'}
    (ho : OldOK X l) (hs : X.supp l ⊆ P.image X.T'.proj) :
    B.supp (labelMap (fineLift X.g X.T X.T' P) (coarseLift X.T' P) l) ⊆ P := by
  let _ : DecidableEq Lattice := Classical.decEq _
  let q := coarseLift X.T' P
  let f := fineLift X.g X.T X.T' P
  have hplace := (place_subset_support X l).trans hs
  have hm := place_map (h.lift_incidence hp) (fits_of_place ho hplace) ho
  change B.place (labelMap f q l) = (X.place l).image q at hm
  have hsub : B.place (labelMap f q l) ⊆ P := by
    rw [hm]
    exact Finset.image_subset_iff.mpr fun x hx => coarseLift_mem (hplace hx)
  have him : (B.place (labelMap f q l)).image X.T'.proj = X.place l := by
    rw [hm, Finset.image_image, show (X.T'.proj : Lattice → G') ∘ q = id from
      funext (fun x => coarseLift_proj x), Finset.image_id]
  obtain ⟨w, hw, hlong, hsmall⟩ := hp.small
  change wide B.g B.T' B.M (if (labelMap f q l).IsMark then 50 else 20)
    (B.place (labelMap f q l)) ⊆ P
  rw [propext (map_isMark l), h.grid_eq, h.M_eq, h.coarse]
  have ht : (0 : ℝ) ≤ if l.IsMark then 50 else 20 := by
    split_ifs <;> norm_num
  apply wide_subset hw hlong hsmall X.g X.M ht hsub
  rw [him]
  exact hs

theorem FoldGeometry.backward (h : FoldGeometry B X) {P : Finset Lattice}
    (hp : Patch X.g X.T X.T' P) {C : Finset (StepLabel G G')}
    (hc : X.ValidSel C) (hs : supportUnion X.supp C = P.image X.T'.proj) :
    ∃ C₀, B.ValidSel C₀ ∧ C₀.image (projLabel X.T X.T') = C ∧
      supportUnion B.supp C₀ = P := by
  let _ : DecidableEq Lattice := Classical.decEq _
  let q := coarseLift X.T' P
  let f := fineLift X.g X.T X.T' P
  let C₀ := C.image (labelMap f q)
  have hsupport l (hl : l ∈ C) : X.supp l ⊆ P.image X.T'.proj :=
    (supp_subset_union X.supp hl).trans (le_of_eq hs)
  have hfit l hl := fits_of_place (oldOK_of_valid hc hl)
    ((place_subset_support X l).trans (hsupport l hl))
  have hf : Function.LeftInverse X.T.proj f := hp.fineLift_proj
  have hq : Function.LeftInverse X.T'.proj q := coarseLift_proj
  have hv : B.ValidSel C₀ :=
    valid_image hc hfit hf.injective.injOn hq.injective.injOn (h.lift_incidence hp).fineTip
  have him : C₀.image (projLabel X.T X.T') = C := by
    change (C.image (labelMap f q)).image (labelMap X.T.proj X.T'.proj) = C
    rw [Finset.image_image, show labelMap X.T.proj X.T'.proj ∘ labelMap f q = id from
      funext (labelMap_leftInverse hf hq), Finset.image_id]
  have hsub : supportUnion B.supp C₀ ⊆ P := by
    intro o ho
    obtain ⟨l, hl, hol⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    exact h.lift_support hp (oldOK_of_valid hc ha) (hsupport a ha) hol
  refine ⟨C₀, hv, him, image_inj hp.coarse_inj hsub (fun _ hx => hx) ?_⟩
  rw [← supportUnion_image (fun l hl => h.project_support (oldOK_of_valid hv hl)), him, hs]

end SigmaModel.TorusGeometry

