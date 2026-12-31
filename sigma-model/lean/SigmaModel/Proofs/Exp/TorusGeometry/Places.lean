module

public import SigmaModel.Proofs.Exp.TorusGeometry.Labels

/-! # Places and anchors of selected factors (L1471, L1752). -/

public section

open scoped Classical

namespace SigmaModel.TorusGeometry

variable {G G' H H' : Type} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup H] [AddCommGroup H']
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n H H'}

/-- The intrinsic test on an inherited label. -/
@[expose] def OldOK (X : StepOn 𝕜 n G G') : StepLabel G G' → Prop
  | .old P J => J.Nonempty ∧ X.T.sites J ⊆ P
  | _ => True

theorem oldOK_of_valid {C : Finset (StepLabel G G')} (h : X.ValidSel C)
    {l : StepLabel G G'} (hl : l ∈ C) : OldOK X l := by
  cases l <;> simp [OldOK]
  exact h.old _ _ hl

theorem old_nonempty {P : Finset G} {J : Finset (EdgeOf G)}
    (h : OldOK X (.old P J)) : P.Nonempty := by
  obtain ⟨e, he⟩ := h.1
  exact ⟨e.1, h.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))⟩

theorem fits_of_place {Q : Finset G'} {l : StepLabel G G'} (ho : OldOK X l)
    (h : X.place l ⊆ Q) :
    Fits X.T X.T' {x | X.T.blockOf X.g X.T' x ∈ Q} (Q : Set G') l := by
  cases l with
  | old P J =>
    have hn := old_nonempty ho
    simp only [StepOn.place, ite_eq_right hn.ne_empty, blocksOf] at h
    refine ⟨fun x hx => h (Finset.mem_image_of_mem _ hx), fun e he => ⟨?_, ?_⟩⟩
    · exact h (Finset.mem_image_of_mem _ (ho.2 (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst he))))
    · exact h (Finset.mem_image_of_mem _ (ho.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem X.T.tip he))))
  | prof a =>
    cases a <;> simpa [StepOn.place, Fits, Finset.insert_subset_iff] using h
  | _ => simpa [StepOn.place, Fits, Finset.insert_subset_iff] using h

variable {f : G → H} {q : G' → H'} {A : Set G} {B : Set G'}

/-- The incidence relations needed to transport a label's placement. -/
structure Incidence (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜 n H H')
    (f : G → H) (q : G' → H') (A : Set G) (B : Set G') : Prop where
  parent : ∀ x ∈ A, Y.T.blockOf Y.g Y.T' (f x) = q (X.T.blockOf X.g X.T' x)
  fineTip : ∀ e : EdgeOf G, e.1 ∈ A → X.T.tip e ∈ A →
    Y.T.tip (edgeMap f e) = f (X.T.tip e)
  coarseTip : ∀ e : EdgeOf G', e.1 ∈ B → X.T'.tip e ∈ B →
    Y.T'.tip (edgeMap q e) = q (X.T'.tip e)

theorem place_map (h : Incidence X Y f q A B) {l : StepLabel G G'}
    (hl : Fits X.T X.T' A B l) (ho : OldOK X l) :
    Y.place (labelMap f q l) = (X.place l).image q := by
  cases l with
  | fineMark e b =>
    have ht : Y.T.tip (f e.1, e.2) = f (X.T.tip e) := h.fineTip e hl.1 hl.2
    simp [labelMap, StepLabel.map, StepOn.place, edgeMap, ht,
      h.parent _ hl.1, h.parent _ hl.2]
  | outMark e =>
    have ht : Y.T'.tip (q e.1, e.2) = q (X.T'.tip e) := h.coarseTip e hl.1 hl.2
    simp [labelMap, StepLabel.map, StepOn.place, edgeMap, ht]
  | old P J =>
    have hn := old_nonempty ho
    simp only [labelMap, StepLabel.map, StepOn.place, ite_eq_right hn.ne_empty,
      ite_eq_right (hn.image f).ne_empty, blocksOf, Finset.image_image]
    exact Finset.image_congr (fun x hx => h.parent x (hl.1 hx))
  | prof a =>
    cases a with
    | inl e =>
      have ht : Y.T.tip (f e.1, e.2) = f (X.T.tip e) := h.fineTip e hl.1 hl.2
      simp [labelMap, StepLabel.map, StepOn.place, edgeMap, ht,
        h.parent _ hl.1, h.parent _ hl.2]
    | inr o => simp [labelMap, StepLabel.map, StepOn.place]
  | _ => simp [labelMap, StepLabel.map, StepOn.place]

omit [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H'] in
theorem map_isMark (l : StepLabel G G') :
    (labelMap f q l).IsMark ↔ l.IsMark := by
  cases l <;> simp [labelMap, StepLabel.map, StepLabel.IsMark]

theorem anchor_map (h : Incidence X Y f q A B) (hq : Set.InjOn q B)
    {l : StepLabel G G'} (hl : Fits X.T X.T' A B l) (ho : OldOK X l)
    (hplace : (X.place l : Set G') ⊆ B) {o : G'} (ho' : o ∈ B) :
    Y.anchor (labelMap f q l) (q o) = X.anchor l o := by
  have heq (a : G') (ha : a ∈ X.place l) : q a = q o ↔ a = o :=
    ⟨hq (hplace ha) ho', congrArg q⟩
  cases l with
  | fineMark e b =>
    have h₁ := heq (X.T.blockOf X.g X.T' e.1) (by simp [StepOn.place])
    have h₂ := heq (X.T.blockOf X.g X.T' (X.T.tip e)) (by simp [StepOn.place])
    have ht : Y.T.tip (f e.1, e.2) = f (X.T.tip e) := h.fineTip e hl.1 hl.2
    simp [labelMap, StepLabel.map, StepOn.anchor, endWeight, edgeMap,
      ht, h.parent _ hl.1, h.parent _ hl.2, h₁, h₂]
  | outMark e =>
    have h₁ := heq e.1 (by simp [StepOn.place])
    have h₂ := heq (X.T'.tip e) (by simp [StepOn.place])
    have ht : Y.T'.tip (q e.1, e.2) = q (X.T'.tip e) := h.coarseTip e hl.1 hl.2
    simp [labelMap, StepLabel.map, StepOn.anchor, coarseEndWeight, edgeMap,
      ht, h₁, h₂]
  | old P J =>
    have hp := place_map h hl ho
    have hcard := Finset.card_image_of_injOn
      (s := X.place (.old P J)) (fun _ ha _ hb he => hq (hplace ha) (hplace hb) he)
    have hm : q o ∈ (X.place (.old P J)).image q ↔ o ∈ X.place (.old P J) := by
      constructor
      · intro ho
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp ho
        rwa [(heq a ha).mp he] at ha
      · exact Finset.mem_image_of_mem _
    simp only [labelMap, StepLabel.map] at hp
    simp [labelMap, StepLabel.map, StepOn.anchor, hp, hm, hcard]
  | prof a =>
    cases a with
    | inl e =>
      have h₁ := heq (X.T.blockOf X.g X.T' e.1) (by simp [StepOn.place])
      have h₂ := heq (X.T.blockOf X.g X.T' (X.T.tip e)) (by simp [StepOn.place])
      have ht : Y.T.tip (f e.1, e.2) = f (X.T.tip e) := h.fineTip e hl.1 hl.2
      simp [labelMap, StepLabel.map, StepOn.anchor, endWeight, edgeMap,
        ht, h.parent _ hl.1, h.parent _ hl.2, h₁, h₂]
    | inr a =>
      simp [labelMap, StepLabel.map, StepOn.anchor, heq a (by simp [StepOn.place])]
  | blockMark a =>
    simp [labelMap, StepLabel.map, StepOn.anchor, heq a (by simp [StepOn.place])]
  | chart a =>
    simp [labelMap, StepLabel.map, StepOn.anchor, heq a (by simp [StepOn.place])]
  | term k a P r =>
    simp [labelMap, StepLabel.map, StepOn.anchor, heq a (by simp [StepOn.place])]

omit [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H'] in
theorem labelMap_leftInverse {f' : H → G} {q' : H' → G'}
    (hf : Function.LeftInverse f' f) (hq : Function.LeftInverse q' q) :
    Function.LeftInverse (labelMap f' q') (labelMap f q) := by
  intro l
  have he (e : EdgeOf G) : edgeMap f' (edgeMap f e) = e := Prod.ext (hf _) rfl
  have he' (e : EdgeOf G') : edgeMap q' (edgeMap q e) = e := Prod.ext (hq _) rfl
  have hi (P : Finset G) : (P.image f).image f' = P := by
    rw [Finset.image_image, show f' ∘ f = id from funext hf, Finset.image_id]
  have hj (J : Finset (EdgeOf G)) : (J.image (edgeMap f)).image (edgeMap f') = J := by
    rw [Finset.image_image, show edgeMap f' ∘ edgeMap f = id from funext he, Finset.image_id]
  have hk (P : Finset G') : (P.image q).image q' = P := by
    rw [Finset.image_image, show q' ∘ q = id from funext hq, Finset.image_id]
  have hq₀ (o : G') : q' (q o) = o := hq o
  cases l with
  | prof a => cases a <;> simp [labelMap, StepLabel.map, hq₀, he]
  | _ => simp [labelMap, StepLabel.map, hq₀, he, he', hi, hj, hk]

end SigmaModel.TorusGeometry

