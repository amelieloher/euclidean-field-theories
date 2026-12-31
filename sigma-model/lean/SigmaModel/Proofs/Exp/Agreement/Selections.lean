module

public import SigmaModel.Proofs.Exp.Agreement.Geometry
public import SigmaModel.Proofs.Step.InitialHalf.Transport
public import SigmaModel.Proofs.Exp.Tests.SelectionTests

/-! Small selections, with common support, graph, anchor and weight (L1049–L1055, L1752). -/

@[expose] public section

open scoped Classical

namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

abbrev PlaneLabel := StepLabel Lattice Lattice

abbrev BoundedSelection {G' Λ : Type} [AddCommGroup G']
    (S : Selections 𝕜 n G' Λ) (P : Finset G') :=
  {C : Finset Λ // S.valid C ∧ S.support C ⊆ P}

/-- The transport data on one small key. -/
structure LocalLift (X : StepOn 𝕜 n G G') (B : StepOn 𝕜 n Lattice Lattice)
    (P : Finset Lattice) : Prop where
  plane : B.T = Periods.plane ∧ B.T' = Periods.plane
  small : ∃ w, 2 < w ∧ X.T'.Long w ∧ IsSmallSet w P
  grid : B.g.IsLawful
  coarse : X.T.IsCoarse B.g X.T'
  threshold : X.u' = B.u'
  forward : ∀ C : BoundedSelection B.selections P,
    let f := projLabel X.T X.T'
    X.ValidSel (C.val.image f) ∧ Set.InjOn f C.val ∧
      ∀ l ∈ C.val, X.supp (f l) = (B.supp l).image X.T'.proj ∧
        ∀ o ∈ B.selections.support C.val, X.anchor (f l) (X.T'.proj o) = B.anchor l o
  backward : ∀ (Q : Finset Lattice), Q ⊆ P → ∀ C : Finset (StepLabel G G'),
    X.ValidSel C → X.selections.support C = Q.image X.T'.proj →
      ∃ C₀, B.ValidSel C₀ ∧ C₀.image (projLabel X.T X.T') = C ∧
        B.selections.support C₀ = Q
  integral : ∀ (C : BoundedSelection B.selections P) V,
    X.selections.weight (C.val.image (projLabel X.T X.T')) V =
      B.selections.weight C.val (fun x => V (X.T'.proj x))

variable {X : StepOn 𝕜 n G G'} {B : StepOn 𝕜 n Lattice Lattice} {P : Finset Lattice}
  (h : LocalLift X B P)

include h

theorem LocalLift.inj : Set.InjOn X.T'.proj (P : Set Lattice) := by
  obtain ⟨w, hw, hl, hs⟩ := h.small
  exact X.T'.proj_injOn_small (by linarith) hl hs

theorem LocalLift.bonds {Q : Finset Lattice} (hQ : Q ⊆ P) :
    X.T'.bondsIn (Q.image X.T'.proj) = (B.T'.bondsIn Q).image X.T'.projEdge := by
  obtain ⟨w, hw, hl, c, hs⟩ := h.small
  rw [h.plane.2]
  exact (X.T'.bondsIn_image_small hw hl ⟨c, fun x hx => hs x (hQ hx)⟩).symm

theorem LocalLift.support (C : BoundedSelection B.selections P) :
    X.selections.support (C.val.image (projLabel X.T X.T')) =
      (B.selections.support C.val).image X.T'.proj := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  simp only [Selections.support, StepOn.selections, supportUnion, Finset.biUnion_image,
    Finset.image_biUnion]
  exact Finset.biUnion_congr rfl fun l hl => (h.forward C).2.2 l hl |>.1

noncomputable def LocalLift.map (C : BoundedSelection B.selections P) :
    BoundedSelection X.selections (P.image X.T'.proj) :=
  ⟨C.val.image (projLabel X.T X.T'), (h.forward C).1,
    (by rw [h.support C]; exact Finset.image_subset_image C.property.2)⟩

noncomputable def LocalLift.equiv :
    BoundedSelection B.selections P ≃ BoundedSelection X.selections (P.image X.T'.proj) :=
  Equiv.ofBijective h.map ⟨by
    intro C D he
    apply Subtype.ext
    exact selection_inj B h.plane h.grid h.coarse h.inj C.property D.property
      (congrArg Subtype.val he), by
    intro C
    let _ : DecidableEq Lattice := Classical.decEq _
    classical
    let Q := P.filter fun o => X.T'.proj o ∈ X.selections.support C.val
    have hQ : Q ⊆ P := Finset.filter_subset _ _
    have he : Q.image X.T'.proj = X.selections.support C.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (C.property.2 hy)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he ▸ hy⟩, he⟩
    obtain ⟨D, hd, hproj, hs⟩ := h.backward Q hQ C.val C.property.1 he.symm
    exact ⟨⟨D, hd, by rw [hs]; exact hQ⟩, Subtype.ext hproj⟩⟩

theorem LocalLift.support_equiv (C : BoundedSelection B.selections P) :
    X.selections.support (h.equiv C).val =
      (B.selections.support C.val).image X.T'.proj :=
  h.support C

theorem LocalLift.graph (C : BoundedSelection B.selections P) :
    X.selections.graph X.T' (h.equiv C).val =
      (B.selections.graph B.T' C.val).image X.T'.projEdge := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  change X.selections.graph X.T' (C.val.image (projLabel X.T X.T')) = _
  simp only [Selections.graph, StepOn.selections, Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro l hl
  rw [(h.forward C).2.2 l hl |>.1, h.bonds]
  exact fun x hx => C.property.2 (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩)

theorem LocalLift.outs (C : BoundedSelection B.selections P) :
    X.selections.outsOf (h.equiv C).val =
      (B.selections.outsOf C.val).image X.T'.projEdge := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  change X.selections.outsOf (C.val.image (projLabel X.T X.T')) = _
  simp only [Selections.outsOf, StepOn.selections, Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro l _
  cases l <;> simp [StepLabel.outs, projLabel, StepLabel.map]

theorem LocalLift.order (C : BoundedSelection B.selections P) :
    ∑ l ∈ (h.equiv C).val, X.selections.order l =
      ∑ l ∈ C.val, B.selections.order l := by
  change ∑ l ∈ C.val.image (projLabel X.T X.T'), l.order = _
  rw [Finset.sum_image (h.forward C).2.1]
  apply Finset.sum_congr rfl
  intro l _
  cases l <;> rfl

theorem LocalLift.card (C : BoundedSelection B.selections P) :
    (h.equiv C).val.card = C.val.card :=
  Finset.card_image_of_injOn (h.forward C).2.1

theorem LocalLift.anchor (C : BoundedSelection B.selections P) {o : Lattice}
    (ho : o ∈ P) :
    ∑ l ∈ (h.equiv C).val, X.anchor l (X.T'.proj o) = ∑ l ∈ C.val, B.anchor l o := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  change ∑ l ∈ C.val.image (projLabel X.T X.T'), X.anchor l (X.T'.proj o) = _
  rw [Finset.sum_image (h.forward C).2.1]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hm : o ∈ B.selections.support C.val
  · exact (h.forward C).2.2 l hl |>.2 o hm
  have hs : B.supp l ⊆ P := fun x hx =>
    C.property.2 (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩)
  have hB := (SelectionTests.proof 𝕜 n Lattice Lattice B).2.2.2.1
  have hX := (SelectionTests.proof 𝕜 n G G' X).2.2.2.1
  have hb : B.anchor l o = 0 := by
    by_contra hn
    exact hm (Finset.mem_biUnion.mpr ⟨l, hl, hB l o hn⟩)
  rw [hb]
  by_contra hn
  have hh := hX _ _ hn
  rw [(h.forward C).2.2 l hl |>.1] at hh
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hh
  have hzo := h.inj (hs hz) ho he
  exact hm (Finset.mem_biUnion.mpr ⟨l, hl, hzo ▸ hz⟩)

theorem LocalLift.connected (C : BoundedSelection B.selections P) :
    Bg.Polymer.connected X.supp (h.equiv C).val ↔ Bg.Polymer.connected B.supp C.val := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  change Bg.Polymer.connected X.supp (C.val.image (projLabel X.T X.T')) ↔ _
  refine (InitialHalf.connected_transport _ _ _ _ (h.forward C).2.1 ?_).symm
  intro a ha b hb
  rw [(h.forward C).2.2 a ha |>.1, (h.forward C).2.2 b hb |>.1]
  exact InitialHalf.disjoint_image_iff _ h.inj
    (fun x hx => C.property.2 (Finset.mem_biUnion.mpr ⟨a, ha, hx⟩))
    (fun x hx => C.property.2 (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩))

theorem LocalLift.base (C : BoundedSelection B.selections P) :
    X.selections.IsBase (h.equiv C).val ↔ B.selections.IsBase C.val := by
  unfold Selections.IsBase
  change (Bg.Polymer.connected X.supp _ ∧ _ ∧ _) ↔ (Bg.Polymer.connected B.supp _ ∧ _ ∧ _)
  rw [h.connected C, h.outs C, Finset.image_eq_empty]
  simp only [C.property.1, (h.equiv C).property.1, true_and]

theorem LocalLift.member_iff (C : BoundedSelection B.selections P) :
    X.selections.IsMember (h.equiv C).val ↔ B.selections.IsMember C.val := by
  unfold Selections.IsMember
  change (Bg.Polymer.connected X.supp _ ∧ _ ∧ _) ↔ (Bg.Polymer.connected B.supp _ ∧ _ ∧ _)
  rw [h.connected C, h.outs C, Finset.image_nonempty]
  simp only [C.property.1, (h.equiv C).property.1, true_and]

theorem LocalLift.weight (C : BoundedSelection B.selections P) (V : Config G' n) :
    X.selections.weight (h.equiv C).val V =
      B.selections.weight C.val (fun x => V (X.T'.proj x)) :=
  h.integral C V

end SigmaModel.OutputAgreement
