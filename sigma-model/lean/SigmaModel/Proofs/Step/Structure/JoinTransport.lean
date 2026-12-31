module

public import SigmaModel.Proofs.Step.Structure.JoinRelabel

/-! Transport a joined cover through a small support or a global symmetry (L2137). -/

public section

namespace SigmaModel.StepRestoration

noncomputable section

local instance (priority := 10000) (α : Type) : DecidableEq α := Classical.decEq α

/-- A finite image is independent of the choice of the equality test. -/
theorem finset_image_classical {α β : Type} (i : DecidableEq β) (f : α → β) (P : Finset α) :
    @Finset.image α β i f P = @Finset.image α β (Classical.decEq β) f P := by
  rw [Subsingleton.elim i (Classical.decEq β)]

private theorem biUnion_classical {α β : Type} (i : DecidableEq β) (P : Finset α)
    (f : α → Finset β) :
    @Finset.biUnion α β i P f = @Finset.biUnion α β (Classical.decEq β) P f := by
  rw [Subsingleton.elim i (Classical.decEq β)]

open Classical Bg.Polymer Selections

variable {A B I I' : Type} {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The finitely many labels relevant to a fixed output key are relabeled injectively. -/
structure CoverRelabeling (supp : I → Finset A) (supp' : I' → Finset B)
    (P : Finset A) (J : Finset (EdgeOf A)) where
  site : A → B
  edge : EdgeOf A → EdgeOf B
  change : I → I'
  site_inj : Set.InjOn site (P : Set A)
  edge_inj : Set.InjOn edge (J : Set (EdgeOf A))
  supp_inj : Function.Injective supp
  supp_image : ∀ l, supp' (change l) = (supp l).image site
  lift_change : ∀ l', supp' l' ⊆ P.image site →
    ∃ l, supp l ⊆ P ∧ change l = l'

variable {supp : I → Finset A} {supp' : I' → Finset B}
  {P : Finset A} {J : Finset (EdgeOf A)} (L : CoverRelabeling supp supp' P J)

private def good (supp : I → Finset A) (P : Finset A) (J : Finset (EdgeOf A)) :
    Set (I ⊕ CorrKey A) :=
  {x | Sum.elim supp Prod.fst x ⊆ P ∧ Sum.elim (fun _ => True) (fun p => p.2 ⊆ J) x}

private noncomputable def keyMap (p : CorrKey A) : CorrKey B :=
  (p.1.image L.site, p.2.image L.edge)

private noncomputable def labelMap : I ⊕ CorrKey A → I' ⊕ CorrKey B :=
  Sum.map L.change (keyMap L)

private theorem key_inj {p q : CorrKey A} (hp : p.1 ⊆ P ∧ p.2 ⊆ J)
    (hq : q.1 ⊆ P ∧ q.2 ⊆ J) (h : keyMap L p = keyMap L q) : p = q := by
  exact Prod.ext (Finset.image_injOn_powerset_of_injOn L.site_inj
    (Finset.mem_powerset.mpr hp.1) (Finset.mem_powerset.mpr hq.1) (congrArg Prod.fst h))
    (Finset.image_injOn_powerset_of_injOn L.edge_inj
      (Finset.mem_powerset.mpr hp.2) (Finset.mem_powerset.mpr hq.2) (congrArg Prod.snd h))

private theorem label_inj : Set.InjOn (labelMap L) (good supp P J) := by
  intro x hx y hy h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have he := Sum.inl.inj h
      have hs : (supp x).image L.site = (supp y).image L.site := by
        rw [← L.supp_image, ← L.supp_image, he]
      exact congrArg Sum.inl (L.supp_inj (Finset.image_injOn_powerset_of_injOn L.site_inj
        (Finset.mem_powerset.mpr hx.1) (Finset.mem_powerset.mpr hy.1) hs))
    | inr y => cases h
  | inr x =>
    cases y with
    | inl y => cases h
    | inr y => exact congrArg Sum.inr (key_inj L hx hy (Sum.inr.inj h))

private theorem label_lift (y : I' ⊕ CorrKey B)
    (hy : y ∈ good supp' (P.image L.site) (J.image L.edge)) :
    ∃ x ∈ good supp P J, labelMap L x = y := by
  cases y with
  | inl y =>
    obtain ⟨x, hx, he⟩ := L.lift_change y hy.1
    exact ⟨Sum.inl x, ⟨hx, trivial⟩, congrArg Sum.inl he⟩
  | inr y =>
    have h₁ : y.1 ∈ (P.image L.site).powerset := Finset.mem_powerset.mpr hy.1
    have h₂ : y.2 ∈ (J.image L.edge).powerset := Finset.mem_powerset.mpr hy.2
    rw [Finset.powerset_image] at h₁ h₂
    simp only [finset_image_classical] at h₁ h₂
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, hj, he'⟩ := Finset.mem_image.mp h₂
    exact ⟨Sum.inr (p,j), ⟨Finset.mem_powerset.mp hp, Finset.mem_powerset.mp hj⟩,
      congrArg Sum.inr (Prod.ext he he')⟩

private theorem support_image (x : I ⊕ CorrKey A) :
    Sum.elim supp' Prod.fst (labelMap L x) = (Sum.elim supp Prod.fst x).image L.site := by
  cases x with
  | inl x => exact L.supp_image x
  | inr x => rfl

private theorem good_of_nonzero {K : WeightFamily 𝕜 n A} {D : I → Config A n → 𝕜}
    {E : Finset (I ⊕ CorrKey A)} {V : Config A n}
    (h : joinCoverSummand K supp D P J E V ≠ 0) :
    (E : Set (I ⊕ CorrKey A)) ⊆ good supp P J := by
  unfold joinCoverSummand at h
  split at h
  · rename_i hc
    intro x hx
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [← hc.2.2.2.2.1]
      exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
    · cases x with
      | inl x => trivial
      | inr x =>
        intro y hy
        have hJ := hc.2.2.2.2.2
        simp only [biUnion_classical] at hJ
        rw [← hJ]
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_toRight.mpr hx, hy⟩
  · exact (h rfl).elim

private theorem union_image {E : Finset (I ⊕ CorrKey A)} :
    supportUnion (Sum.elim supp' Prod.fst) (E.image (labelMap L)) =
      (supportUnion (Sum.elim supp Prod.fst) E).image L.site := by
  simp only [supportUnion, Finset.image_biUnion, Finset.biUnion_image, support_image]

private theorem bonds_image (E : Finset (I ⊕ CorrKey A)) :
    (E.image (labelMap L)).toRight.biUnion Prod.snd =
      (E.toRight.biUnion Prod.snd).image L.edge := by
  simp only [labelMap, toRight_image, Finset.image_biUnion, Finset.biUnion_image, keyMap]

private theorem condition_image {E : Finset (I ⊕ CorrKey A)}
    (hE : ↑E ⊆ good supp P J) :
    (connected (Sum.elim supp' Prod.fst) (E.image (labelMap L)) ∧
      pairwiseDisjoint Prod.fst (E.image (labelMap L)).toRight ∧
      (∀ l ∈ (E.image (labelMap L)).toLeft, ∃ α ∈ (E.image (labelMap L)).toRight,
        ¬ Disjoint (supp' l) α.1) ∧
      (∀ α ∈ (E.image (labelMap L)).toRight, α.2.Nonempty) ∧
      supportUnion (Sum.elim supp' Prod.fst) (E.image (labelMap L)) = P.image L.site ∧
      (E.image (labelMap L)).toRight.biUnion Prod.snd = J.image L.edge) ↔
    (connected (Sum.elim supp Prod.fst) E ∧ pairwiseDisjoint Prod.fst E.toRight ∧
      (∀ l ∈ E.toLeft, ∃ α ∈ E.toRight, ¬ Disjoint (supp l) α.1) ∧
      (∀ α ∈ E.toRight, α.2.Nonempty) ∧ supportUnion (Sum.elim supp Prod.fst) E = P ∧
      E.toRight.biUnion Prod.snd = J) := by
  have hconn := connected_image_iff (f := Sum.elim supp Prod.fst)
    (g := Sum.elim supp' Prod.fst) (m := labelMap L) E
    (fun x hx y hy h => label_inj L (hE hx) (hE hy) h) (fun x hx y hy => by
      rw [support_image, support_image]
      exact disjoint_image_iff L.site_inj (hE hx).1 (hE hy).1)
  rw [hconn, union_image, bonds_image]
  simp only [labelMap, toLeft_image, toRight_image]
  have hpd := pairwiseDisjoint_image_iff (f := (Prod.fst : CorrKey A → Finset A))
    (g := (Prod.fst : CorrKey B → Finset B)) (m := keyMap L) E.toRight
    (fun x hx y hy h => key_inj L (hE (Finset.mem_toRight.mp hx))
      (hE (Finset.mem_toRight.mp hy)) h)
    (fun x hx y hy => disjoint_image_iff L.site_inj
      (hE (Finset.mem_toRight.mp hx)).1 (hE (Finset.mem_toRight.mp hy)).1)
  rw [hpd]
  have hsu : supportUnion (Sum.elim supp Prod.fst) E ⊆ P := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
    exact (hE ha).1 hax
  have hj : E.toRight.biUnion Prod.snd ⊆ J := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
    exact (hE (Finset.mem_toRight.mp ha)).2 hax
  have hsu' : (supportUnion (Sum.elim supp Prod.fst) E).image L.site = P.image L.site ↔
      supportUnion (Sum.elim supp Prod.fst) E = P := by
    exact ⟨Finset.image_injOn_powerset_of_injOn L.site_inj
      (Finset.mem_powerset.mpr hsu) (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
        congrArg (Finset.image L.site)⟩
  have hj' : (E.toRight.biUnion Prod.snd).image L.edge = J.image L.edge ↔
      E.toRight.biUnion Prod.snd = J := by
    exact ⟨Finset.image_injOn_powerset_of_injOn L.edge_inj
      (Finset.mem_powerset.mpr hj) (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
        congrArg (Finset.image L.edge)⟩
  rw [hsu', hj']
  have hcontact : (∀ l ∈ E.toLeft.image L.change, ∃ α ∈ E.toRight.image (keyMap L),
      ¬ Disjoint (supp' l) α.1) ↔
      (∀ l ∈ E.toLeft, ∃ α ∈ E.toRight, ¬ Disjoint (supp l) α.1) := by
    constructor
    · intro h l hl
      obtain ⟨a, ha, hd⟩ := h (L.change l) (Finset.mem_image_of_mem _ hl)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [L.supp_image] at hd
      refine ⟨b, hb, fun hs => hd ?_⟩
      exact (disjoint_image_iff L.site_inj
        (hE (Finset.mem_toLeft.mp hl)).1 (hE (Finset.mem_toRight.mp hb)).1).mpr hs
    · intro h l hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, hb, hd⟩ := h a ha
      refine ⟨keyMap L b, Finset.mem_image_of_mem _ hb, ?_⟩
      rw [L.supp_image]
      exact fun hs => hd ((disjoint_image_iff L.site_inj
        (hE (Finset.mem_toLeft.mp ha)).1 (hE (Finset.mem_toRight.mp hb)).1).mp hs)
  have hNE : (∀ a ∈ E.toRight.image (keyMap L), a.2.Nonempty) ↔
      (∀ a ∈ E.toRight, a.2.Nonempty) := by
    constructor
    · intro h a ha
      have hh := h (keyMap L a) (Finset.mem_image_of_mem _ ha)
      exact Finset.image_nonempty.mp hh
    · intro h a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (h b hb).image L.edge
  rw [hcontact, hNE]

/-- The cover join transports when its factors agree at their local keys. -/
theorem join_relabel (K : WeightFamily 𝕜 n A) (K' : WeightFamily 𝕜 n B)
    (D : I → Config A n → 𝕜) (D' : I' → Config B n → 𝕜) (V : Config B n)
    (hK : ∀ Q E, Q ⊆ P → E ⊆ J →
      K' (Q.image L.site) (E.image L.edge) V = K Q E (fun x => V (L.site x)))
    (hD : ∀ l, supp l ⊆ P → D' (L.change l) V = D l (fun x => V (L.site x))) :
    joinCover K' supp' D' (P.image L.site) (J.image L.edge) V =
      joinCover K supp D P J (fun x => V (L.site x)) := by
  unfold joinCover
  refine tsum_finset_image (label_inj L) (label_lift L) (fun _ => good_of_nonzero)
    (fun _ => good_of_nonzero) ?_
  intro E hE
  unfold joinCoverSummand
  simp only [biUnion_classical]
  apply if_congr (condition_image L hE)
  · rw [Finset.prod_image (fun x hx y hy h => label_inj L (hE hx) (hE hy) h)]
    apply Finset.prod_congr rfl
    intro x hx
    cases x with
    | inl x => simp only [labelMap, Sum.map_inl, Sum.elim_inl, hD x (hE hx).1]
    | inr x => exact hK x.1 x.2 (hE hx).1 (hE hx).2
  · rfl

end

end SigmaModel.StepRestoration

