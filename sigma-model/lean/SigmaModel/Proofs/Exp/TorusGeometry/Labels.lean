module

public import SigmaModel.Defs.Exp.Opened

/-! # Transport of the geometric selection tests (L1485–L1486, L1752). -/

public section

open scoped Classical

namespace SigmaModel.TorusGeometry

variable {G G' H H' : Type} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup H] [AddCommGroup H']

/-- A site map acts on positively based bonds by retaining their direction. -/
@[expose] def edgeMap (f : G → H) (e : EdgeOf G) : EdgeOf H := (f e.1, e.2)

/-- The fine and coarse coordinates read by a label are confined to the indicated sets. -/
@[expose] def Fits (T : Periods G) (U : Periods G') (A : Set G) (B : Set G') :
    StepLabel G G' → Prop
  | .fineMark e _ | .prof (.inl e) => e.1 ∈ A ∧ T.tip e ∈ A
  | .outMark e => e.1 ∈ B ∧ U.tip e ∈ B
  | .old P J => (↑P : Set G) ⊆ A ∧ ∀ e ∈ J, e.1 ∈ A ∧ T.tip e ∈ A
  | .blockMark o | .prof (.inr o) | .chart o => o ∈ B
  | .term _ o P _ => o ∈ B ∧ (↑P : Set G') ⊆ B

variable {f : G → H} {q : G' → H'} {T : Periods G} {U : Periods G'}
variable {A : Set G} {B : Set G'}

@[expose] noncomputable def labelMap (f : G → H) (q : G' → H') :=
  StepLabel.map f (edgeMap f) q (edgeMap q)

omit [AddCommGroup G] [AddCommGroup H] in
theorem edgeMap_inj (hf : Set.InjOn f A) : Set.InjOn (edgeMap f) {e | e.1 ∈ A} := by
  intro e he d hd h
  exact Prod.ext (hf he hd (congrArg Prod.fst h)) (congrArg (fun e : EdgeOf H => e.2) h)

theorem image_inj {α β : Type} [DecidableEq β] {φ : α → β} {S : Set α}
    (hφ : Set.InjOn φ S) {P Q : Finset α}
    (hP : (↑P : Set α) ⊆ S) (hQ : (↑Q : Set α) ⊆ S)
    (h : P.image φ = Q.image φ) : P = Q := by
  ext x
  constructor <;> intro hx
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp
      (h ▸ Finset.mem_image_of_mem φ hx)
    rwa [hφ (hQ hy) (hP hx) he] at hy
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp
      (h.symm ▸ Finset.mem_image_of_mem φ hx)
    rwa [hφ (hP hy) (hQ hx) he] at hy

omit [AddCommGroup H] [AddCommGroup H'] in
theorem labelMap_inj (hf : Set.InjOn f A) (hq : Set.InjOn q B) :
    Set.InjOn (labelMap f q) {l | Fits T U A B l} := by
  intro a ha b hb he
  cases a <;> cases b <;> simp [labelMap, StepLabel.map] at he ⊢
  · exact ⟨edgeMap_inj hf ha.1 hb.1 he.1, he.2⟩
  · exact hq ha hb he
  · exact edgeMap_inj hq ha.1 hb.1 he
  · exact ⟨image_inj hf ha.1 hb.1 he.1,
      image_inj (edgeMap_inj hf) (fun e h => (ha.2 e h).1)
        (fun e h => (hb.2 e h).1) he.2⟩
  · rename_i a b
    cases a <;> cases b <;> simp at he ⊢
    · exact edgeMap_inj hf ha.1 hb.1 he
    · exact hq ha hb he
  · exact hq ha hb he
  · exact ⟨he.1, hq ha.1 hb.1 he.2.1, image_inj hq ha.2 hb.2 he.2.2.1, he.2.2.2⟩

omit [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H'] in
private theorem fine_mem {C : Finset (StepLabel G G')} {e : EdgeOf H} {b : Bool} :
    StepLabel.fineMark e b ∈ C.image (labelMap f q) ↔
      ∃ d, StepLabel.fineMark d b ∈ C ∧ edgeMap f d = e := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    cases l <;> simp [labelMap, StepLabel.map] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, hl, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact Finset.mem_image.mpr ⟨_, hd, rfl⟩

omit [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H'] in
private theorem old_mem {C : Finset (StepLabel G G')} {P : Finset H} {J : Finset (EdgeOf H)} :
    StepLabel.old P J ∈ C.image (labelMap f q) ↔
      ∃ Q I, StepLabel.old Q I ∈ C ∧ Q.image f = P ∧ I.image (edgeMap f) = J := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    cases l <;> simp [labelMap, StepLabel.map] at he
    exact ⟨_, _, hl, he⟩
  · rintro ⟨Q, I, h, rfl, rfl⟩
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

omit [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H'] in
private theorem term_mem {C : Finset (StepLabel G G')} {k : TermKind}
    {o : H'} {P : Finset H'} {r : Fin 3} :
    StepLabel.term k o P r ∈ C.image (labelMap f q) ↔
      ∃ a Q, StepLabel.term k a Q r ∈ C ∧ q a = o ∧ Q.image q = P := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    cases l <;> simp [labelMap, StepLabel.map] at he
    obtain ⟨rfl, ho, hP, rfl⟩ := he
    exact ⟨_, _, hl, ho, hP⟩
  · rintro ⟨a, Q, h, rfl, rfl⟩
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n H H'}

theorem valid_image {C : Finset (StepLabel G G')} (hC : X.ValidSel C)
    (hfit : ∀ l ∈ C, Fits X.T X.T' A B l)
    (hf : Set.InjOn f A) (hq : Set.InjOn q B)
    (ht : ∀ e : EdgeOf G, e.1 ∈ A → X.T.tip e ∈ A →
      Y.T.tip (edgeMap f e) = f (X.T.tip e)) :
    Y.ValidSel (C.image (labelMap f q)) := by
  have he : Set.InjOn (edgeMap f) {e | e.1 ∈ A} := edgeMap_inj hf
  constructor
  · intro e h
    obtain ⟨a, ha, ha'⟩ := fine_mem.mp h.1
    obtain ⟨b, hb, hb'⟩ := fine_mem.mp h.2
    have hab := he (hfit _ ha).1 (hfit _ hb).1 (ha'.trans hb'.symm)
    exact hC.declared a ⟨ha, hab ▸ hb⟩
  · intro P J h
    obtain ⟨Q, I, hl, rfl, rfl⟩ := old_mem.mp h
    obtain ⟨hn, hs⟩ := hC.old Q I hl
    refine ⟨hn.image _, ?_⟩
    intro x hx
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨_, ⟨e, he', rfl⟩, rfl⟩ | ⟨_, ⟨e, he', rfl⟩, rfl⟩
    · exact Finset.mem_image_of_mem _ (hs (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst he')))
    · rw [ht e ((hfit _ hl).2 e he').1 ((hfit _ hl).2 e he').2]
      exact Finset.mem_image_of_mem _ (hs (Finset.mem_union_right _
        (Finset.mem_image_of_mem X.T.tip he')))
  · intro P J Q I hp hq' hn
    obtain ⟨P₀, J₀, hp₀, rfl, rfl⟩ := old_mem.mp hp
    obtain ⟨Q₀, I₀, hq₀, rfl, rfl⟩ := old_mem.mp hq'
    have hd := hC.disjoint P₀ J₀ Q₀ I₀ hp₀ hq₀ (by
      intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hn rfl)
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hy
    have h := hf ((hfit _ hp₀).1 ha) ((hfit _ hq₀).1 hb) hb'.symm
    exact Finset.disjoint_left.mp hd ha (h ▸ hb)
  · intro e
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := fine_mem.mp h
      obtain ⟨P, J, hl, hj⟩ := (hC.assigned d).mp hd
      exact ⟨P.image f, J.image (edgeMap f), Finset.mem_image.mpr ⟨_, hl, rfl⟩,
        Finset.mem_image_of_mem _ hj⟩
    · rintro ⟨P, J, hl, hj⟩
      obtain ⟨Q, I, hQ, rfl, rfl⟩ := old_mem.mp hl
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      exact fine_mem.mpr ⟨d, (hC.assigned d).mpr ⟨Q, I, hQ, hd⟩, rfl⟩
  · intro k o P r r' hr hr'
    obtain ⟨a, Q, ha, hao, hQP⟩ := term_mem.mp hr
    obtain ⟨b, R, hb, hbo, hRP⟩ := term_mem.mp hr'
    have heq := hq (hfit _ ha).1 (hfit _ hb).1 (hao.trans hbo.symm)
    have hQR := image_inj hq (hfit _ ha).2 (hfit _ hb).2 (hQP.trans hRP.symm)
    subst b
    subst R
    exact hC.power k a Q r r' ha hb

end SigmaModel.TorusGeometry
