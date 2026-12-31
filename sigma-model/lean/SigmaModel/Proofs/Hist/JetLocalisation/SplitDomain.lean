module

public import SigmaModel.Proofs.Hist.JetLocalisation.TupleSplit
public import SigmaModel.Proofs.Hist.JetLocalisation.SideGeometry

/-! A short insertion domain splits over the separated label sets, P2:L2278. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {I : Fin m → X ⊕ Y} {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
  {C c₀ cPath M : ℝ} {P s : ℕ} {A D : Finset (Fin m)}

structure SplitDomain (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (c₀ cPath M : ℝ)
    (s : ℕ) (I : Fin m → X ⊕ Y) (A D : Finset (Fin m)) (γ : d.Collection) : Prop where
  rules : RuleProperties d C P c₀ cPath
  size : SizeBound d M
  scale : 1 ≤ s
  cover : A ∪ D = Finset.univ
  separation : 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D)
  valid : Collection.Valid d.cap γ

omit [DecidableEq X] [DecidableEq Y] in
theorem leftShort_meets {g : d.Word}
    (hg : g ∈ memberList (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ))
    (hγ : Collection.Valid d.cap γ) :
    g.IsHistory d.cap ∧ g ∈ shortHistory d M s ∧
      (g.sites ∩ Compact.neighbourhood (jetSites d I A) s).Nonempty := by
  obtain ⟨j, hj⟩ := mem_memberList.mp hg
  have h := shortCollection_eq_inr hj
  exact ⟨(hγ.1 j g h.1).1, h.2.2.1,
    by simpa only [HistLog.jetSites_sub, HistLog.map_univ_orderEmb] using h.2.2.2.2⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem SplitDomain.memberList_split (H : SplitDomain d C P c₀ cPath M s I A D γ) (g : d.Word) :
    g ∈ memberList (shortCollection d E r M s I γ) ↔
      g ∈ memberList (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ) ∨
      g ∈ memberList (shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ) := by
  let η := shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ
  let ξ := shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ
  have hsep (j : J) : ∀ a b, η j = Sum.inr a → ξ j = Sum.inr b → False := by
    intro a b ha hb
    have e := Sum.inr.inj ((shortCollection_eq_inr ha).1.symm.trans
      (shortCollection_eq_inr hb).1)
    subst b
    obtain ⟨hh, hs, hA⟩ := leftShort_meets (mem_memberList.mpr ⟨j, ha⟩) H.valid
    have hD := (leftShort_meets (mem_memberList.mpr ⟨j, hb⟩) H.valid).2.2
    exact shortHistory_cannot_meet_both H.scale H.separation H.size hh hs hA hD
  rw [shortCollection_split H.cover]
  constructor
  · intro hg
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    change Sum.elim (fun _ => ξ j) Sum.inr (η j) = Sum.inr g at hj
    cases h : η j with
    | inl u => exact Or.inr (mem_memberList.mpr ⟨j, by simpa only [h, Sum.elim_inl] using hj⟩)
    | inr x =>
      exact Or.inl (mem_memberList.mpr ⟨j, h.trans (by simpa only [h, Sum.elim_inr] using hj)⟩)
  · rintro (hg | hg)
    · obtain ⟨j, hj⟩ := mem_memberList.mp hg
      exact mem_memberList.mpr ⟨j, by simp only [mergeCollections, hj, Sum.elim_inr]⟩
    · obtain ⟨j, hj⟩ := mem_memberList.mp hg
      refine mem_memberList.mpr ⟨j, ?_⟩
      change Sum.elim (fun _ => ξ j) Sum.inr (η j) = Sum.inr g
      cases h : η j with
      | inl u => exact hj
      | inr a => exact (hsep j a g h hj).elim

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem meets_of_part {S : Finset (Fin m)} {g : d.Word} {K : Finset (Fin m)}
    (hK : K.Nonempty) (hKS : K ⊆ S) (h : jetSites d I K ⊆ g.sites) :
    (g.sites ∩ Compact.neighbourhood (jetSites d I S) s).Nonempty := by
  obtain ⟨i, hi⟩ := hK
  let x := d.blockOf (I i)
  have hx : x ∈ jetSites d I S := Finset.mem_image_of_mem _ (hKS hi)
  exact ⟨x, Finset.mem_inter.mpr ⟨h (Finset.mem_image_of_mem _ hi),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem SplitDomain.insertionAllowed_split (H : SplitDomain d C P c₀ cPath M s I A D γ)
    {T V : Finset (Fin m)} (hT : T ⊆ A) (hV : V ⊆ D) (h : Disjoint T V)
    (P₁ : Finpartition T) (P₂ : Finpartition V) (g : P₁.parts → d.Word) (f : P₂.parts → d.Word) :
    insertionAllowed d (mergeTuples h P₁ P₂ (g, f)) E (shortHistory d M s) r I
        (shortCollection d E r M s I γ) ↔
      insertionAllowed d g E (shortHistory d M s) r I
        (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ) ∧
      insertionAllowed d f E (shortHistory d M s) r I
        (shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ) := by
  let e := mergePartEquiv h P₁ P₂
  let x := mergeTuples h P₁ P₂ (g, f)
  let L := shortHistory d M s
  let η := shortCollection d E r M s I γ
  let η₁ := shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ
  let η₂ := shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ
  have hl (K : P₁.parts) : x (e (.inl K)) = g K := mergeTuples_inl h P₁ P₂ g f K
  have hr (K : P₂.parts) : x (e (.inr K)) = f K := mergeTuples_inr h P₁ P₂ g f K
  change insertionAllowed d x E L r I η ↔
    insertionAllowed d g E L r I η₁ ∧ insertionAllowed d f E L r I η₂
  constructor
  · intro hg
    refine ⟨⟨fun K => ?_, fun K J hne => ?_⟩, ⟨fun K => ?_, fun K J hne => ?_⟩⟩
    · have hK := hg.1 (e (.inl K))
      rw [hl] at hK
      exact ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1,
        fun q hq => hK.2.2.2.2.2 q ((H.memberList_split q).mpr (Or.inl hq))⟩
    · simpa only [hl] using hg.2 (e (.inl K)) (e (.inl J))
        (fun he => hne (Sum.inl.inj (e.injective he)))
    · have hK := hg.1 (e (.inr K))
      rw [hr] at hK
      exact ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1,
        fun q hq => hK.2.2.2.2.2 q ((H.memberList_split q).mpr (Or.inr hq))⟩
    · simpa only [hr] using hg.2 (e (.inr K)) (e (.inr J))
        (fun he => hne (Sum.inr.inj (e.injective he)))
  · rintro ⟨hg, hf⟩
    have hAm (K : P₁.parts) := meets_of_part (P₁.nonempty_of_mem_parts K.2)
      ((P₁.le K.2).trans hT) (hg.1 K).2.2.2.2.1 (s := s)
    have hDm (K : P₂.parts) := meets_of_part (P₂.nonempty_of_mem_parts K.2)
      ((P₂.le K.2).trans hV) (hf.1 K).2.2.2.2.1 (s := s)
    refine ⟨fun K => ?_, fun K J hne => ?_⟩
    · obtain ⟨K | K, rfl⟩ := e.surjective K
      · rw [hl]
        have hk := hg.1 K
        refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha => ?_⟩
        rcases (H.memberList_split a).mp ha with ha | ha
        · exact hk.2.2.2.2.2 a ha
        · obtain ⟨h, hs, hD⟩ := leftShort_meets ha H.valid
          exact compatible_of_sites_disjoint H.rules (shortSites_disjoint H.scale H.separation
            H.size hk.1 h hk.2.2.1 hs (hAm K) hD)
      · rw [hr]
        have hk := hf.1 K
        refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha => ?_⟩
        rcases (H.memberList_split a).mp ha with ha | ha
        · obtain ⟨h, hs, hA⟩ := leftShort_meets ha H.valid
          exact compatible_of_sites_disjoint H.rules (shortSites_disjoint H.scale H.separation
            H.size h hk.1 hs hk.2.2.1 hA (hDm K)).symm
        · exact hk.2.2.2.2.2 a ha
    · obtain ⟨K | K, rfl⟩ := e.surjective K <;> obtain ⟨J | J, rfl⟩ := e.surjective J
      · rw [hl, hl]
        exact hg.2 K J (fun he => hne (he ▸ rfl))
      · rw [hl, hr]
        exact compatible_of_sites_disjoint H.rules (shortSites_disjoint H.scale H.separation
          H.size (hg.1 K).1 (hf.1 J).1 (hg.1 K).2.2.1 (hf.1 J).2.2.1 (hAm K) (hDm J))
      · rw [hr, hl]
        exact compatible_of_sites_disjoint H.rules (shortSites_disjoint H.scale H.separation
          H.size (hg.1 J).1 (hf.1 K).1 (hg.1 J).2.2.1 (hf.1 K).2.2.1 (hAm J) (hDm K)).symm
      · rw [hr, hr]
        exact hf.2 K J (fun he => hne (he ▸ rfl))

end SigmaModel.HistoryJetLocalisation

