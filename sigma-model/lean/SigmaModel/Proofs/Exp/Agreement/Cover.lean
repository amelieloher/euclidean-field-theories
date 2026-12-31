module

public import SigmaModel.Proofs.Exp.Agreement.CoverKeys

/-! Reindexing the joined signed cover by its support and assigned bonds (L1714–L1719, L1752). -/

public section

open scoped Classical

namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

private abbrev joinWithin {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ)
    (T : Periods Y) (P : Finset Y) : Selections.CorrKey Y ⊕ Finset Λ → Prop :=
  Sum.elim (fun l => l.1 ⊆ P ∧ T.sites l.2 ⊆ l.1)
    (fun C => S.valid C ∧ S.support C ⊆ P)

variable {X : StepOn 𝕜 n G G'} {B : StepOn 𝕜 n Lattice Lattice} {P : Finset Lattice}
  (h : LocalLift X B P)

private noncomputable def joinEquiv :
    Subtype (joinWithin B.selections B.T' P) ≃
      Subtype (joinWithin X.selections X.T' (P.image X.T'.proj)) :=
  (Equiv.subtypeSum (p := joinWithin B.selections B.T' P)).trans
    ((h.corrEquiv.sumCongr h.equiv).trans
      (Equiv.subtypeSum (p := joinWithin X.selections X.T' (P.image X.T'.proj))).symm)

private noncomputable def joinMap (X : StepOn 𝕜 n G G') :
    Selections.CorrKey Lattice ⊕ Finset PlaneLabel →
      Selections.CorrKey G' ⊕ Finset (StepLabel G G') :=
  Sum.map (fun l => (l.1.image X.T'.proj, l.2.image X.T'.projEdge))
    (fun C => C.image (projLabel X.T X.T'))

private theorem joinEquiv_apply (a : Subtype (joinWithin B.selections B.T' P)) :
    (joinEquiv h a).val = joinMap X a.val := by
  rcases a with ⟨a | a, ha⟩ <;> rfl

include h in
private theorem join_inj :
    Set.InjOn (joinMap X) {a | joinWithin B.selections B.T' P a} := by
  intro a ha b hb he
  exact congrArg Subtype.val ((joinEquiv h).injective (Subtype.ext (by
    simpa only [joinEquiv_apply] using he) : joinEquiv h ⟨a, ha⟩ = joinEquiv h ⟨b, hb⟩))

include h in
private theorem join_supp {a : Selections.CorrKey Lattice ⊕ Finset PlaneLabel}
    (ha : joinWithin B.selections B.T' P a) :
    X.selections.joinSupp (joinMap X a) = (B.selections.joinSupp a).image X.T'.proj := by
  cases a with
  | inl l => rfl
  | inr C => exact h.support ⟨C, ha⟩

private theorem join_supp_subset {a : Selections.CorrKey Lattice ⊕ Finset PlaneLabel}
    (ha : joinWithin B.selections B.T' P a) : B.selections.joinSupp a ⊆ P := by
  cases a with
  | inl l => exact ha.1
  | inr C => exact ha.2

private theorem right_image (D : Finset (Selections.CorrKey Lattice ⊕ Finset PlaneLabel)) :
    (D.image (joinMap X)).toRight =
      D.toRight.image (fun C => C.image (projLabel X.T X.T')) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  ext C
  simp only [Finset.mem_toRight, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | inl l => contradiction
    | inr D => exact ⟨D, ha, Sum.inr.inj he⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨Sum.inr D, hD, rfl⟩

private theorem left_image (D : Finset (Selections.CorrKey Lattice ⊕ Finset PlaneLabel)) :
    (D.image (joinMap X)).toLeft =
      D.toLeft.image (fun l => (l.1.image X.T'.proj, l.2.image X.T'.projEdge)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  ext l
  simp only [Finset.mem_toLeft, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | inl k => exact ⟨k, ha, Sum.inl.inj he⟩
    | inr C => contradiction
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Sum.inl k, hk, rfl⟩

include h in
private theorem join_test (D : Finset (Selections.CorrKey Lattice ⊕ Finset PlaneLabel))
    (hD : ∀ a ∈ D, joinWithin B.selections B.T' P a) :
    X.selections.IsJoined (D.image (joinMap X)) ↔ B.selections.IsJoined D := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hi := (join_inj h).mono hD
  have hs : ∀ a ∈ D, ∀ b ∈ D,
      Disjoint (B.selections.joinSupp a) (B.selections.joinSupp b) ↔
      Disjoint (X.selections.joinSupp (joinMap X a)) (X.selections.joinSupp (joinMap X b)) := by
    intro a ha b hb
    rw [join_supp h (hD a ha), join_supp h (hD b hb)]
    exact InitialHalf.disjoint_image_iff _ h.inj (join_supp_subset (hD a ha))
      (join_supp_subset (hD b hb))
  have hc := InitialHalf.connected_transport _ _ _ _ hi hs
  have hr : ∀ C ∈ D.toRight, B.selections.valid C ∧ B.selections.support C ⊆ P :=
    fun C hC => hD (Sum.inr C) (Finset.mem_toRight.mp hC)
  have hpair : pairwiseDisjoint X.selections.support (D.image (joinMap X)).toRight ↔
      pairwiseDisjoint B.selections.support D.toRight := by
    unfold pairwiseDisjoint
    rw [right_image (X := X)]
    simp only [Finset.forall_mem_image]
    constructor
    · intro hh C hC E hE hne
      have hn : C.image (projLabel X.T X.T') ≠ E.image (projLabel X.T X.T') := by
        intro he
        have h' : joinMap X (Sum.inr C) = joinMap X (Sum.inr E) := congrArg Sum.inr he
        exact hne (Sum.inr.inj (hi (Finset.mem_toRight.mp hC) (Finset.mem_toRight.mp hE) h'))
      exact (hs _ (Finset.mem_toRight.mp hC) _ (Finset.mem_toRight.mp hE)).mpr
        (hh hC hE hn)
    · intro hh C hC E hE hne
      exact (hs _ (Finset.mem_toRight.mp hC) _ (Finset.mem_toRight.mp hE)).mp
        (hh C hC E hE (fun he => hne (congrArg _ he)))
  unfold Selections.IsJoined
  rw [← hc, hpair, right_image (X := X), left_image (X := X)]
  simp only [Finset.forall_mem_image, Finset.exists_mem_image]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · exact forall_congr' fun C => forall_congr' fun hC => h.member_iff ⟨C, hr C hC⟩
  · apply forall_congr'
    intro l
    apply forall_congr'
    intro hl
    apply exists_congr
    intro C
    apply and_congr_right
    intro hC
    exact not_congr (hs _ (Finset.mem_toLeft.mp hl) _ (Finset.mem_toRight.mp hC)).symm

include h in
private theorem cover_transport (D : Finset (Selections.CorrKey Lattice ⊕ Finset PlaneLabel))
    (hD : ∀ a ∈ D, joinWithin B.selections B.T' P a) (V : Config G' n)
    (J : Finset (EdgeOf Lattice)) (hJ : B.T'.sites J ⊆ P) :
    X.selections.coverSummand X.T' X.u' (P.image X.T'.proj) (J.image X.T'.projEdge)
      (D.image (joinMap X)) V =
      B.selections.coverSummand B.T' B.u' P J D (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hi := (join_inj h).mono hD
  have hs : supportUnion X.selections.joinSupp (D.image (joinMap X)) =
      (supportUnion B.selections.joinSupp D).image X.T'.proj := by
    simp only [supportUnion, Finset.biUnion_image, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun a ha => join_supp h (hD a ha)
  have hu : supportUnion B.selections.joinSupp D ⊆ P := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
    exact join_supp_subset (hD a ha) hx
  have hs' : supportUnion X.selections.joinSupp (D.image (joinMap X)) =
      P.image X.T'.proj ↔ supportUnion B.selections.joinSupp D = P := by
    rw [hs]
    exact Finset.image_eq_image_iff_of_injOn h.inj hu (Finset.Subset.refl _)
  have ho : (D.image (joinMap X)).toRight.biUnion X.selections.outsOf =
      (D.toRight.biUnion B.selections.outsOf).image X.T'.projEdge := by
    rw [right_image (X := X), Finset.biUnion_image, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun C hC =>
      h.outs ⟨C, hD _ (Finset.mem_toRight.mp hC)⟩
  have he : (D.image (joinMap X)).toRight.biUnion X.selections.outsOf =
      J.image X.T'.projEdge ↔ D.toRight.biUnion B.selections.outsOf = J := by
    rw [ho]
    constructor
    · intro he
      have hiE : Set.InjOn X.T'.projEdge {e : EdgeOf Lattice | e.1 ∈ P} :=
        fun e he f hf heq => Prod.ext (h.inj he hf (congrArg Prod.fst heq))
          (congrArg (fun e : EdgeOf G' => e.2) heq)
      apply finset_image_eq hiE _ _ he
      · intro e he
        obtain ⟨C, hC, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
        have hb := (SelectionTests.proof 𝕜 n Lattice Lattice B).2.2.1 l he
        exact (hD (Sum.inr C) (Finset.mem_toRight.mp hC)).2
          (Finset.mem_biUnion.mpr ⟨l, hl, (Finset.mem_product.mp
            (Finset.mem_filter.mp hb).1).1⟩)
      · intro e he
        exact hJ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    · exact congrArg (Finset.image X.T'.projEdge)
  unfold Selections.coverSummand
  simp only [join_test h D hD, hs', he]
  split_ifs
  · rw [Finset.prod_image hi]
    apply Finset.prod_congr rfl
    intro a ha
    cases a with
    | inl l => exact h.corr ⟨l, hD _ ha⟩ V
    | inr C => exact h.member ⟨C, hD _ ha⟩ V
  · rfl

private theorem cover_support {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ)
    (T : Periods Y) (u : ℝ) (P : Finset Y) (J : Finset (EdgeOf Y)) (V : Config Y n)
    (D : Finset (Selections.CorrKey Y ⊕ Finset Λ))
    (hD : S.coverSummand T u P J D V ≠ 0) :
    ∀ a ∈ D, joinWithin S T P a := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  unfold Selections.coverSummand at hD
  split_ifs at hD with ht
  · intro a ha
    have hs : S.joinSupp a ⊆ P := fun y hy => ht.2.1 ▸ Finset.mem_biUnion.mpr ⟨a, ha, hy⟩
    cases a with
    | inl l =>
      refine ⟨hs, ?_⟩
      by_contra hn
      apply hD
      apply Finset.prod_eq_zero ha
      exact corr_zero_of_bad_key S T u l V hn
    | inr C => exact ⟨(ht.1.2.2.1 C (Finset.mem_toRight.mpr ha)).2.1, hs⟩
  · exact (hD rfl).elim

include h in
theorem LocalLift.coverOut (J : Finset (EdgeOf Lattice)) (hJ : B.T'.sites J ⊆ P)
    (V : Config G' n) :
    X.coverOut (P.image X.T'.proj) (J.image X.T'.projEdge) V =
      B.coverOut P J (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  unfold StepOn.coverOut Selections.coverOut
  symm
  apply tsum_finset_equiv (joinEquiv h)
  · exact cover_support _ _ _ _ _ _
  · exact cover_support _ _ _ _ _ _
  · intro D
    have he : D.image (Subtype.val ∘ joinEquiv h) =
        (D.image Subtype.val).image (joinMap X) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun a _ => joinEquiv_apply h a
    have hD : ∀ a ∈ D.image Subtype.val, joinWithin B.selections B.T' P a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact b.property
    exact (cover_transport h _ hD V J hJ).symm.trans
      (congrArg (fun E => X.selections.coverSummand X.T' X.u' (P.image X.T'.proj)
        (J.image X.T'.projEdge) E V) he.symm)

end SigmaModel.OutputAgreement
