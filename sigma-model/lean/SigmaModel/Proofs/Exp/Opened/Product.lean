module

public import SigmaModel.Statements.Exp.Product
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# OpenedProduct (L1444–L1469, L1481–L1484)

At a fixed pattern and old cover, the optional labels are independent choices of a profile,
a chart difference, or one of the three parts of an exponent.
-/

public section

namespace SigmaModel
namespace OpenedProduct

open Classical Finset

private abbrev ExponentKey (G' : Type) := TermKind × G' × Finset G'

private abbrev OptionalKey (G G' : Type) :=
  (EdgeOf G ⊕ G') ⊕ (G' ⊕ ExponentKey G')

private def Part {G G' : Type} : OptionalKey G G' → Type
  | .inl _ | .inr (.inl _) => Unit
  | .inr (.inr _) => Fin 3

private instance {G G' : Type} (k : OptionalKey G G') : Fintype (Part k) := by
  rcases k with a | (o | p)
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Fin 3))

private def optionalLabel {G G' : Type} : (k : OptionalKey G G') → Part k → StepLabel G G'
  | .inl a, _ => .prof a
  | .inr (.inl o), _ => .chart o
  | .inr (.inr p), r => .term p.1 p.2.1 p.2.2 r

private def optionalKey {G G' : Type} : StepLabel G G' → Option (OptionalKey G G')
  | .prof a => some (.inl a)
  | .chart o => some (.inr (.inl o))
  | .term κ o P _ => some (.inr (.inr (κ, o, P)))
  | _ => none

private theorem key_optionalLabel {G G' : Type} (k : OptionalKey G G') (r : Part k) :
    optionalKey (optionalLabel k r) = some k := by
  rcases k with a | (o | ⟨κ, o, P⟩) <;> rfl

private theorem optionalLabel_injective {G G' : Type} (k : OptionalKey G G') :
    Function.Injective (optionalLabel k) := by
  rcases k with a | (o | p)
  · intro r t _
    change Unit at r t
    exact Subsingleton.elim r t
  · intro r t _
    change Unit at r t
    exact Subsingleton.elim r t
  · intro r t h
    exact (StepLabel.term.inj h).2.2.2

private def fixedLabel {G G' : Type} (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) : StepLabel G G' → Prop
  | .fineMark e b => Sum.inl e ∈ m ∧ b = decide (e ∈ Γ.biUnion Prod.snd)
  | .blockMark o => Sum.inr (Sum.inl o) ∈ m
  | .outMark e => Sum.inr (Sum.inr e) ∈ m
  | .old P J => (P, J) ∈ Γ
  | _ => False

private noncomputable def fixedLabels {G G' : Type} [Fintype G] [Fintype G']
    (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) :
    Finset (StepLabel G G') :=
  univ.filter (fixedLabel m Γ)

private def labelChoice {G G' : Type} (k : OptionalKey G G') :
    Option (Part k) → Finset (StepLabel G G')
  | none => ∅
  | some r => {optionalLabel k r}

private theorem mem_labelChoice {G G' : Type} {l : StepLabel G G'} {k : OptionalKey G G'}
    {r : Option (Part k)} : l ∈ labelChoice k r ↔ ∃ t, r = some t ∧ l = optionalLabel k t := by
  cases r <;> simp [labelChoice]

private noncomputable def assemble {G G' : Type} [Fintype G] [Fintype G']
    (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (c : (k : OptionalKey G G') → Option (Part k)) : Finset (StepLabel G G') :=
  fixedLabels m Γ ∪ univ.biUnion (fun k => labelChoice k (c k))

private theorem mem_assemble {G G' : Type} [Fintype G] [Fintype G']
    (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (c : (k : OptionalKey G G') → Option (Part k)) (l : StepLabel G G') :
    l ∈ assemble m Γ c ↔ fixedLabel m Γ l ∨
      ∃ k t, c k = some t ∧ l = optionalLabel k t := by
  simp [assemble, fixedLabels, mem_labelChoice]

private theorem mem_assemble_fixed {G G' : Type} [Fintype G] [Fintype G']
    {m : Finset (Mark G G')} {Γ : Finset (Finset G × Finset (EdgeOf G))}
    {c : (k : OptionalKey G G') → Option (Part k)} {l : StepLabel G G'}
    (hl : optionalKey l = none) : l ∈ assemble m Γ c ↔ fixedLabel m Γ l := by
  rw [mem_assemble, or_iff_left]
  rintro ⟨k, t, _, rfl⟩
  simp [key_optionalLabel] at hl

private theorem mem_assemble_optional {G G' : Type} [Fintype G] [Fintype G']
    {m : Finset (Mark G G')} {Γ : Finset (Finset G × Finset (EdgeOf G))}
    {c : (k : OptionalKey G G') → Option (Part k)} (k : OptionalKey G G') (r : Part k) :
    optionalLabel k r ∈ assemble m Γ c ↔ c k = some r := by
  rw [mem_assemble]
  have hfixed : ¬ fixedLabel m Γ (optionalLabel k r) := by
    rcases k with a | (o | p) <;> exact not_false
  rw [or_iff_right hfixed]
  constructor
  · rintro ⟨j, t, ht, he⟩
    have hj : k = j := by
      simpa only [key_optionalLabel, Option.some.injEq] using congrArg optionalKey he
    subst j
    rwa [optionalLabel_injective k he]
  · intro hr
    exact ⟨k, r, hr, rfl⟩

variable {G G' : Type}

private theorem fine_mem_pattern {C : Finset (StepLabel G G')} (e : EdgeOf G) :
    Sum.inl e ∈ StepOn.patternOf C ↔ ∃ b, StepLabel.fineMark e b ∈ C := by
  rw [StepOn.patternOf, mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases l <;> simp_all [StepLabel.marks]
    rename_i b
    cases b <;> simp_all
  · rintro ⟨b, hb⟩
    exact ⟨.fineMark e b, hb, by simp [StepLabel.marks]⟩

private theorem block_mem_pattern {C : Finset (StepLabel G G')} (o : G') :
    Sum.inr (Sum.inl o) ∈ StepOn.patternOf C ↔ StepLabel.blockMark o ∈ C := by
  rw [StepOn.patternOf, mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases l <;> simp_all [StepLabel.marks]
  · intro ho
    exact ⟨.blockMark o, ho, by simp [StepLabel.marks]⟩

private theorem out_mem_pattern {C : Finset (StepLabel G G')} (e : EdgeOf G') :
    Sum.inr (Sum.inr e) ∈ StepOn.patternOf C ↔ StepLabel.outMark e ∈ C := by
  rw [StepOn.patternOf, mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases l <;> simp_all [StepLabel.marks]
  · intro he
    exact ⟨.outMark e, he, by simp [StepLabel.marks]⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [AddCommGroup G] [AddCommGroup G']

private theorem active_iff (X : StepOn 𝕜 n G G') {C : Finset (StepLabel G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))}
    (hv : X.ValidSel C) (ho : ∀ P J, StepLabel.old P J ∈ C ↔ (P, J) ∈ Γ)
    (e : EdgeOf G) : StepLabel.fineMark e true ∈ C ↔ e ∈ Γ.biUnion Prod.snd := by
  rw [hv.assigned, mem_biUnion]
  constructor
  · rintro ⟨P, J, hj, he⟩
    exact ⟨(P, J), (ho P J).mp hj, he⟩
  · rintro ⟨⟨P, J⟩, hj, he⟩
    exact ⟨P, J, (ho P J).mpr hj, he⟩

private theorem fine_mem_valid (X : StepOn 𝕜 n G G') {C : Finset (StepLabel G G')}
    {m : Finset (Mark G G')} {Γ : Finset (Finset G × Finset (EdgeOf G))}
    (hv : X.ValidSel C) (hp : StepOn.patternOf C = m)
    (ho : ∀ P J, StepLabel.old P J ∈ C ↔ (P, J) ∈ Γ) (e : EdgeOf G) (b : Bool) :
    StepLabel.fineMark e b ∈ C ↔ fixedLabel m Γ (.fineMark e b) := by
  have hm : Sum.inl e ∈ m ↔ ∃ d, StepLabel.fineMark e d ∈ C := by
    rw [← hp, fine_mem_pattern]
  have ha := active_iff X hv ho e
  have hdecl (d : Bool) (hd : StepLabel.fineMark e d ∈ C) :
      d = decide (e ∈ Γ.biUnion Prod.snd) := by
    cases d
    · exact (decide_eq_false (fun he => hv.declared e ⟨ha.mpr he, hd⟩)).symm
    · exact (decide_eq_true (ha.mp hd)).symm
  constructor
  · intro hb
    exact ⟨hm.mpr ⟨b, hb⟩, hdecl b hb⟩
  · intro hb
    change Sum.inl e ∈ m ∧ b = decide (e ∈ Γ.biUnion Prod.snd) at hb
    obtain ⟨d, hd⟩ := hm.mp hb.1
    rwa [hb.2.trans (hdecl d hd).symm]

variable [Fintype G] [Fintype G']

private noncomputable def selectionFiber (X : StepOn 𝕜 n G G') (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) : Finset (Finset (StepLabel G G')) :=
  univ.filter fun C =>
    X.ValidSel C ∧ StepOn.patternOf C = m ∧ ∀ P J, StepLabel.old P J ∈ C ↔ (P, J) ∈ Γ

private theorem assemble_mem_fiber (X : StepOn 𝕜 n G G') (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (hΓ : IsSignedCover (Γ.biUnion Prod.snd) Γ)
    (hsite : ∀ α ∈ Γ, X.T.sites α.2 ⊆ α.1) (hmark : ∀ e ∈ Γ.biUnion Prod.snd, Sum.inl e ∈ m)
    (c : (k : OptionalKey G G') → Option (Part k)) :
    assemble m Γ c ∈ selectionFiber X m Γ := by
  let C := assemble m Γ c
  have hfine (e : EdgeOf G) (b : Bool) :
      StepLabel.fineMark e b ∈ C ↔ Sum.inl e ∈ m ∧ b = decide (e ∈ Γ.biUnion Prod.snd) :=
    mem_assemble_fixed rfl
  have hold (P : Finset G) (J : Finset (EdgeOf G)) :
      StepLabel.old P J ∈ C ↔ (P, J) ∈ Γ :=
    mem_assemble_fixed rfl
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hold⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro e ⟨ht, hf⟩
      exact Bool.noConfusion (((hfine e true).mp ht).2.trans ((hfine e false).mp hf).2.symm)
    · intro P J h
      exact ⟨hΓ.2.1 (P, J) ((hold P J).mp h), hsite (P, J) ((hold P J).mp h)⟩
    · intro P J P' J' h h' hne
      exact hΓ.1 ((hold P J).mp h) ((hold P' J').mp h') hne
    · intro e
      rw [hfine]
      constructor
      · rintro ⟨_, he⟩
        obtain ⟨⟨P, J⟩, h, hj⟩ := mem_biUnion.mp (of_decide_eq_true he.symm)
        exact ⟨P, J, (hold P J).mpr h, hj⟩
      · rintro ⟨P, J, h, hj⟩
        have he : e ∈ Γ.biUnion Prod.snd := mem_biUnion.mpr ⟨(P, J), (hold P J).mp h, hj⟩
        exact ⟨hmark e he, (decide_eq_true he).symm⟩
    · intro κ o P r t hr ht
      let k : OptionalKey G G' := .inr (.inr (κ, o, P))
      have hr' := (mem_assemble_optional k r).mp hr
      have ht' := (mem_assemble_optional k t).mp ht
      exact Option.some.inj (hr'.symm.trans ht')
  · ext a
    rcases a with e | (o | e)
    · change Sum.inl e ∈ StepOn.patternOf C ↔ Sum.inl e ∈ m
      rw [fine_mem_pattern]
      constructor
      · rintro ⟨b, hb⟩
        exact ((hfine e b).mp hb).1
      · intro he
        exact ⟨_, (hfine e _).mpr ⟨he, rfl⟩⟩
    · rw [block_mem_pattern]
      exact mem_assemble_fixed rfl
    · rw [out_mem_pattern]
      exact mem_assemble_fixed rfl

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem assemble_injective (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) : Function.Injective (assemble m Γ) := by
  intro c d h
  funext k
  have hsome (r : Part k) : c k = some r ↔ d k = some r := by
    rw [← mem_assemble_optional (m := m) (Γ := Γ), h, mem_assemble_optional]
  cases hc : c k with
  | none =>
      cases hd : d k with
      | none => rfl
      | some r => simpa [hc] using (hsome r).mpr hd
  | some r => exact ((hsome r).mp hc).symm

private noncomputable def chooseParts (C : Finset (StepLabel G G')) (k : OptionalKey G G') :
    Option (Part k) :=
  if h : ∃ r, optionalLabel k r ∈ C then some (Classical.choose h) else none

omit [Fintype G] [Fintype G'] in
private theorem chooseParts_eq (X : StepOn 𝕜 n G G') {C : Finset (StepLabel G G')}
    (hv : X.ValidSel C) (k : OptionalKey G G') (r : Part k) :
    chooseParts C k = some r ↔ optionalLabel k r ∈ C := by
  classical
  by_cases h : ∃ t, optionalLabel k t ∈ C
  · rw [chooseParts, dite_eq_left h, Option.some.injEq]
    have ht := Classical.choose_spec h
    refine ⟨fun he => he ▸ ht, fun hr => ?_⟩
    rcases k with a | (o | ⟨κ, o, P⟩)
    · exact Subsingleton.elim (α := Unit) _ _
    · exact Subsingleton.elim (α := Unit) _ _
    · exact hv.power κ o P _ _ ht hr
  · rw [chooseParts, dite_eq_right h]
    exact ⟨by simp, fun hr => (h ⟨r, hr⟩).elim⟩

private theorem assemble_chooseParts (X : StepOn 𝕜 n G G') {m : Finset (Mark G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} {C : Finset (StepLabel G G')}
    (hC : C ∈ selectionFiber X m Γ) : assemble m Γ (chooseParts C) = C := by
  obtain ⟨hv, hp, ho⟩ := (mem_filter.mp hC).2
  have hopt (k : OptionalKey G G') (r : Part k) :
      optionalLabel k r ∈ assemble m Γ (chooseParts C) ↔ optionalLabel k r ∈ C :=
    (mem_assemble_optional k r).trans (chooseParts_eq X hv k r)
  ext l
  cases l with
  | fineMark e b =>
      exact (mem_assemble_fixed rfl).trans (fine_mem_valid X hv hp ho e b).symm
  | blockMark o =>
      refine (mem_assemble_fixed rfl).trans ?_
      change Sum.inr (Sum.inl o) ∈ m ↔ _
      rw [← hp, block_mem_pattern]
  | outMark e =>
      refine (mem_assemble_fixed rfl).trans ?_
      change Sum.inr (Sum.inr e) ∈ m ↔ _
      rw [← hp, out_mem_pattern]
  | old P J => exact (mem_assemble_fixed rfl).trans (ho P J).symm
  | prof a => exact hopt (.inl a) ()
  | chart o => exact hopt (.inr (.inl o)) ()
  | term κ o P r => exact hopt (.inr (.inr (κ, o, P))) r

private noncomputable def choiceWeight (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (k : OptionalKey G G') : Option (Part k) → 𝕜
  | none => 1
  | some r => X.factor s (optionalLabel k r)

omit [Fintype G] [Fintype G'] in
private theorem prod_labelChoice (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (k : OptionalKey G G') (r : Option (Part k)) :
    ∏ l ∈ labelChoice k r, X.factor s l = choiceWeight X s k r := by
  cases r <;> simp [labelChoice, choiceWeight]

private theorem prod_fixedLabels (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (Γ : Finset (Finset G × Finset (EdgeOf G))) :
    ∏ l ∈ fixedLabels s.m Γ, X.factor s l = ∏ α ∈ Γ, X.factor s (.old α.1 α.2) := by
  let old : (Finset G × Finset (EdgeOf G)) ↪ StepLabel G G' :=
    ⟨fun α => .old α.1 α.2, fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h⟩
  have hsub : Γ.map old ⊆ fixedLabels s.m Γ := by
    intro l hl
    obtain ⟨⟨P, J⟩, hj, rfl⟩ := mem_map.mp hl
    exact mem_filter.mpr ⟨mem_univ _, hj⟩
  have hone (l) (hl : l ∈ fixedLabels s.m Γ) (hn : l ∉ Γ.map old) : X.factor s l = 1 := by
    have h := (mem_filter.mp hl).2
    cases l with
    | fineMark e b => rfl
    | blockMark o => rfl
    | outMark e => rfl
    | old P J => exact (hn (mem_map.mpr ⟨(P, J), h, rfl⟩)).elim
    | prof a => exact h.elim
    | chart o => exact h.elim
    | term κ o P r => exact h.elim
  calc
    _ = ∏ l ∈ Γ.map old, X.factor s l := (prod_subset hsub hone).symm
    _ = _ := prod_map _ _ _

private theorem prod_assemble (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (c : (k : OptionalKey G G') → Option (Part k)) :
    ∏ l ∈ assemble s.m Γ c, X.factor s l =
      (∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * ∏ k, choiceWeight X s k (c k) := by
  have hdis : Disjoint (fixedLabels s.m Γ) (univ.biUnion (fun k => labelChoice k (c k))) := by
    refine disjoint_left.mpr fun {l} hl hl' => ?_
    have hnone : optionalKey l = none := by
      have h := (mem_filter.mp hl).2
      cases l <;> first | rfl | exact h.elim
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hl'
    obtain ⟨r, _, rfl⟩ := mem_labelChoice.mp hk
    simp [key_optionalLabel] at hnone
  have hpair : (↑(univ : Finset (OptionalKey G G')) : Set (OptionalKey G G')).PairwiseDisjoint
      (fun k => labelChoice k (c k)) := by
    intro k _ j _ hkj
    refine disjoint_left.mpr fun {l} hl hl' => hkj ?_
    obtain ⟨r, _, hr⟩ := mem_labelChoice.mp hl
    obtain ⟨t, _, ht⟩ := mem_labelChoice.mp hl'
    exact Option.some.inj ((key_optionalLabel k r).symm.trans
      ((congrArg optionalKey (hr.symm.trans ht)).trans (key_optionalLabel j t)))
  rw [assemble, prod_union hdis, prod_fixedLabels, prod_biUnion hpair]
  simp only [prod_labelChoice]

private theorem sum_powerPart (w : 𝕜) :
    ∑ r : Fin 3, StepOn.powerPart r w = NormedSpace.exp w - 1 := by
  rw [Fin.sum_univ_three]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [StepOn.powerPart, ite_eq_right h10, ite_eq_right h20, ite_eq_right h21, ite_true]
  rw [sub_sub (NormedSpace.exp w - 1) w, add_comm (w + w ^ 2 / 2), sub_add_cancel]

private theorem prod_sum_choiceWeight (X : StepOn 𝕜 n G G') (s : StepState n G G') :
    (∏ k : OptionalKey G G', ∑ r, choiceWeight X s k r) = X.opened s := by
  let W (k : OptionalKey G G') := ∑ r, choiceWeight X s k r
  change (∏ k, W k) = X.opened s
  rw [Fintype.prod_sum_type W,
    Fintype.prod_sum_type (fun k : G' ⊕ ExponentKey G' => W (.inr k)),
    StepOn.opened, mul_assoc]
  have hp (a : EdgeOf G ⊕ G') : W (.inl a) = 1 + X.factor s (.prof a) := by
    dsimp only [W]
    rw [Fintype.sum_option]
    change 1 + (∑ _ : Unit, X.factor s (.prof a)) = _
    simp
  have hc (o : G') : W (.inr (.inl o)) = 1 + X.factor s (.chart o) := by
    dsimp only [W]
    rw [Fintype.sum_option]
    change 1 + (∑ _ : Unit, X.factor s (.chart o)) = _
    simp
  have ht (p : ExponentKey G') :
      W (.inr (.inr p)) =
        1 + ((X.att s (X.place (.term p.1 p.2.1 p.2.2 0)) : ℝ) : 𝕜) *
          (NormedSpace.exp (X.expo s p.1 p.2.1 p.2.2) - 1) := by
    dsimp only [W]
    rw [Fintype.sum_option]
    change 1 + (∑ r : Fin 3,
      ((X.att s (insert p.2.1 p.2.2) : ℝ) : 𝕜) * StepOn.powerPart r (X.expo s p.1 p.2.1 p.2.2))
        = _
    rw [← mul_sum, sum_powerPart]
    rfl
  simp only [hp, hc, ht]

end OpenedProduct

open Classical Finset OpenedProduct in
/-- The finite selection expansion at a fixed pattern and old cover (L1444–L1469, L1481–L1484). -/
theorem OpenedProduct.proof : OpenedProduct.Stmt := by
  intro 𝕜 _ n G G' _ _ _ _ X s Γ hΓ hsite hmark
  change (∑ C ∈ selectionFiber X s.m Γ, ∏ l ∈ C, X.factor s l) = _
  calc
    _ = ∑ c, ∏ l ∈ assemble s.m Γ c, X.factor s l := by
      symm
      refine sum_nbij (assemble s.m Γ) (fun c _ => assemble_mem_fiber X s.m Γ hΓ hsite hmark c)
        (by intro c _ d _ h; exact assemble_injective s.m Γ h) ?_ (fun _ _ => rfl)
      intro C hC
      exact ⟨chooseParts C, mem_univ _, assemble_chooseParts X hC⟩
    _ = _ := by
      simp only [prod_assemble, ← mul_sum, ← Fintype.prod_sum, prod_sum_choiceWeight]

end SigmaModel
