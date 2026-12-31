module

public import SigmaModel.Proofs.Hist.RetainedMatch.Reference
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# HistoryRetainedMatch: transport of collections (P2:L2176)

A measure preserving equivalence of retained words which preserves disjointness
of the label sets induces a measure preserving equivalence of the retained
collections. Each word is moved to the slot of its new least failing label.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryInverseExists
open scoped ENNReal Nat

namespace SigmaModel.HistoryRetainedMatch

open Hist

noncomputable section

variable {X Y B J X' Y' B' J' : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J]
  [Fintype B'] [DecidableEq B'] [Fintype J'] [LinearOrder J'] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {block' : X' → B'} {obsBlock' : Y' → B'}
  {rules' : J' → MoveRule X' Y' B' block' obsBlock' n}
  {budget budget' : ℕ} {A : Set (Word rules (budget := budget))}
  {A' : Set (Word rules' (budget := budget'))} {c : ℕ}

theorem isFiniteMeasure_comap_val {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    IsFiniteMeasure (μ.comap (Subtype.val : s → α)) :=
  ⟨by rw [comap_subtype_coe_apply hs]; exact measure_lt_top _ _⟩

open Classical in
/-- The image of a slot entry. -/
def liftS (e : A → A') (u : Unit ⊕ Word rules (budget := budget)) :
    Unit ⊕ Word rules' (budget := budget') :=
  Sum.elim (fun _ => Sum.inl ())
    (fun g => if h : g ∈ A then Sum.inr (e ⟨g, h⟩).val else Sum.inl ()) u

/-- The image of a collection. -/
def push (e : A → A') (γ : Collection rules budget) : Collection rules' budget' :=
  fun j' => slot j' (Finset.univ.toList.map fun j => liftS e (γ j))

omit [Fintype B] [Fintype B'] [Fintype J] [Fintype J'] [LinearOrder J] [LinearOrder J'] in
theorem liftS_eq_inr (e : A → A') (u : Unit ⊕ Word rules (budget := budget))
    (g' : Word rules' (budget := budget')) :
    liftS e u = Sum.inr g' ↔ ∃ g : A, u = Sum.inr g.val ∧ (e g).val = g' := by
  rcases u with u | g
  · refine ⟨fun h => absurd h Sum.inl_ne_inr, ?_⟩
    rintro ⟨g, h, -⟩
    exact absurd h Sum.inl_ne_inr
  · unfold liftS
    rw [Sum.elim_inr]
    by_cases h : g ∈ A
    · rw [dite_eq_left h]
      refine ⟨fun H => ⟨⟨g, h⟩, rfl, Sum.inr_injective H⟩, ?_⟩
      rintro ⟨g₀, h0, rfl⟩
      obtain rfl : g₀ = ⟨g, h⟩ := Subtype.ext (Sum.inr_injective h0).symm
      rfl
    · rw [dite_eq_right h]
      refine ⟨fun H => absurd H Sum.inl_ne_inr, ?_⟩
      rintro ⟨g₀, h0, -⟩
      exact absurd (Sum.inr_injective h0 ▸ g₀.2) h

omit [Fintype B] [Fintype B'] in
theorem push_eq_inr (hA' : ∀ g ∈ A', g.IsHistory c) (e : A → A')
    (hdis : ∀ g h : A, Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1)
    {γ : Collection rules budget} (hγ : γ ∈ RColl A) (j' : J')
    (g' : Word rules' (budget := budget')) :
    push e γ j' = Sum.inr g' ↔
      (∃ j, ∃ g : A, γ j = Sum.inr g.val ∧ (e g).val = g') ∧ Lead j' g' := by
  have hm : ∀ h' : Word rules' (budget := budget'),
      Sum.inr h' ∈ (Finset.univ.toList.map fun j => liftS e (γ j)) ↔
        ∃ j, ∃ g : A, γ j = Sum.inr g.val ∧ (e g).val = h' := by
    intro h'
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, liftS_eq_inr]
  unfold push
  rw [slot_eq_inr_iff, hm]
  intro a b ha hb la lb
  obtain ⟨j, g, hg, rfl⟩ := (hm a).1 ha
  obtain ⟨k, h, hh, rfl⟩ := (hm b).1 hb
  by_cases hjk : j = k
  · subst hjk
    obtain rfl : g = h := Subtype.ext (Sum.inr_injective (hg.symm.trans hh))
    rfl
  · exact absurd ((hdis g h).1 (hγ.2 j k _ _ hjk hg hh))
      (not_disjoint_of_lead (hA' _ (e g).2) (hA' _ (e h).2) la lb)

omit [Fintype B] [Fintype B'] in
theorem push_mem (hA' : ∀ g ∈ A', g.IsHistory c) (e : A → A')
    (hdis : ∀ g h : A, Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1)
    {γ : Collection rules budget} (hγ : γ ∈ RColl A) : push e γ ∈ RColl A' := by
  have h := push_eq_inr hA' e hdis hγ
  refine ⟨fun j' g' hg' => ?_, fun j' k' a b hne ha hb => ?_⟩
  · obtain ⟨⟨j, g, -, rfl⟩, hl⟩ := (h j' g').1 hg'
    exact ⟨(e g).2, hl⟩
  · obtain ⟨⟨j, g, hg, rfl⟩, hl⟩ := (h j' a).1 ha
    obtain ⟨⟨k, g₂, hg₂, rfl⟩, hl₂⟩ := (h k' b).1 hb
    by_cases hjk : j = k
    · subst hjk
      obtain rfl : g = g₂ := Subtype.ext (Sum.inr_injective (hg.symm.trans hg₂))
      exact absurd (hl.unique hl₂) hne
    · exact (hdis g g₂).1 (hγ.2 j k _ _ hjk hg hg₂)

omit [Fintype B] [Fintype B'] in
theorem push_symm_push (hA : ∀ g ∈ A, g.IsHistory c) (hA' : ∀ g ∈ A', g.IsHistory c)
    (e : A ≃ A')
    (hdis : ∀ g h : A, Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1)
    {γ : Collection rules budget} (hγ : γ ∈ RColl A) :
    push e.symm (push e γ) = γ := by
  have hdis' : ∀ g h : A', Disjoint g.1.1.1 h.1.1.1 ↔
      Disjoint (e.symm g).1.1.1 (e.symm h).1.1.1 := by
    intro g h
    rw [hdis, e.apply_symm_apply, e.apply_symm_apply]
  have h1 := push_eq_inr hA' e hdis hγ
  have h2 := push_eq_inr hA e.symm hdis' (push_mem hA' e hdis hγ)
  have key : ∀ j g, push e.symm (push e γ) j = Sum.inr g ↔ γ j = Sum.inr g := by
    intro j g
    rw [h2]
    constructor
    · rintro ⟨⟨j', g', hg', rfl⟩, hl⟩
      obtain ⟨⟨k, g₀, hk, h0⟩, -⟩ := (h1 j' _).1 hg'
      obtain rfl : e g₀ = g' := Subtype.ext h0
      rw [e.symm_apply_apply] at hl ⊢
      rw [hl.unique (hγ.1 _ _ hk).2]
      exact hk
    · intro hg
      obtain ⟨hgA, hl⟩ := hγ.1 _ _ hg
      obtain ⟨j', hj'⟩ := exists_lead (hA' _ (e ⟨g, hgA⟩).2)
      refine ⟨⟨j', e ⟨g, hgA⟩, (h1 _ _).2 ⟨⟨j, ⟨g, hgA⟩, hg, rfl⟩, hj'⟩, ?_⟩, hl⟩
      rw [e.symm_apply_apply]
  funext j
  rcases hp : γ j with u | g
  · rcases hq : push e.symm (push e γ) j with v | g
    · rfl
    · rw [(key j g).1 hq] at hp
      exact absurd hp Sum.inr_ne_inl
  · exact (key j g).2 hp

omit [Fintype B] [Fintype B'] in
theorem push_toColl (hA : ∀ g ∈ A, g.IsHistory c) (hA' : ∀ g ∈ A', g.IsHistory c)
    (e : A → A')
    (hdis : ∀ g h : A, Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1)
    {k : ℕ} (w : Fin k → A) (hw : Compat fun i => (w i).val) :
    push e (toColl fun i => (w i).val) = toColl fun i => (e (w i)).val := by
  have hw' : Compat fun i => (e (w i)).val := fun i i' h => (hdis _ _).1 (hw i i' h)
  have hm := toColl_mem hA (fun i => (w i).2) hw
  have t := toColl_eq_inr_iff (fun i => hA _ (w i).2) hw
  have t' := toColl_eq_inr_iff (fun i => hA' _ (e (w i)).2) hw'
  have key : ∀ j' g', push e (toColl fun i => (w i).val) j' = Sum.inr g' ↔
      toColl (fun i => (e (w i)).val) j' = Sum.inr g' := by
    intro j' g'
    rw [push_eq_inr hA' e hdis hm, t']
    refine and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨j, g, hg, rfl⟩
      obtain ⟨⟨i, hi⟩, -⟩ := (t j _).1 hg
      exact ⟨i, by rw [Subtype.ext hi]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := exists_lead (hA _ (w i).2)
      exact ⟨j, w i, (t _ _).2 ⟨⟨i, rfl⟩, hj⟩, rfl⟩
  funext j'
  rcases hp : toColl (fun i => (e (w i)).val) j' with u | g
  · rcases hq : push e (toColl fun i => (w i).val) j' with v | g
    · rfl
    · rw [(key j' g).1 hq] at hp
      exact absurd hp Sum.inr_ne_inl
  · exact (key j' g).2 hp

omit [Fintype B] [Fintype B'] [Fintype J'] [LinearOrder J] in
theorem measurable_push (hA : MeasurableSet A) (e : A → A') (he : Measurable e) :
    Measurable (push (budget := budget) e) := by
  classical
  have hlift : Measurable (liftS (rules := rules) (budget := budget) e) := by
    refine measurable_fun_sum measurable_const ?_
    exact Measurable.dite (s := A) (measurable_inr.comp (measurable_subtype_coe.comp he))
      measurable_const hA
  refine Measurable.of_eval fun j' => ?_
  exact measurable_slot j' _ (fun j (γ : Collection rules budget) => liftS e (γ j)) fun j =>
    hlift.comp (measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j)

omit [Fintype B] [Fintype B'] [Fintype J'] [LinearOrder J] [LinearOrder J'] in
private theorem pi_reference_tuple (hprob : ∀ j, IsProbabilityMeasure (rules j).reference)
    (hA : MeasurableSet A) (k : ℕ) {E : Set (Fin k → Word rules (budget := budget))}
    (hE : MeasurableSet E) :
    Measure.pi (fun _ : Fin k => (wordReference (rules := rules) (budget := budget)).restrict A) E =
      Measure.pi (fun _ : Fin k =>
          (wordReference (rules := rules) (budget := budget)).comap (Subtype.val : A → _))
        ((fun w i => (w i).val) ⁻¹' E) := by
  have := finite_wordReference (budget := budget) hprob
  have hv : Measurable (Subtype.val : A → Word rules (budget := budget)) := measurable_subtype_coe
  have h : (wordReference (rules := rules) (budget := budget)).restrict A =
      ((wordReference (rules := rules) (budget := budget)).comap
        (Subtype.val : A → _)).map Subtype.val := (map_comap_subtype_coe hA _).symm
  have hf : IsFiniteMeasure ((wordReference (rules := rules) (budget := budget)).comap
      (Subtype.val : A → _)) := isFiniteMeasure_comap_val hA
  rw [h, ← Measure.pi_map_pi (μ := fun _ : Fin k =>
      (wordReference (rules := rules) (budget := budget)).comap (Subtype.val : A → _))
      (f := fun _ => Subtype.val) fun _ => hv.aemeasurable,
    Measure.map_apply (by fun_prop) hE]

omit [Fintype B] [Fintype B'] in
/-- The induced equivalence of retained collections. -/
theorem collections_transport (hprob : ∀ j, IsProbabilityMeasure (rules j).reference)
    (hprob' : ∀ j, IsProbabilityMeasure (rules' j).reference) {cap cap' : ℕ} (hc : c ≤ cap)
    (hc' : c ≤ cap') (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hAh : ∀ g ∈ A, g.IsHistory c) (hAh' : ∀ g ∈ A', g.IsHistory c) (e : A ≃ᵐ A')
    (he : MeasurePreserving e
      ((wordReference (rules := rules) (budget := budget)).comap Subtype.val)
      ((wordReference (rules := rules') (budget := budget')).comap Subtype.val))
    (hdis : ∀ g h : A, Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1) :
    ∃ f : RColl A ≃ᵐ RColl A',
      MeasurePreserving f
        ((collectionReference (rules := rules) (budget := budget) cap).comap Subtype.val)
        ((collectionReference (rules := rules') (budget := budget') cap').comap Subtype.val) ∧
      ∀ (γ : RColl A) (g : A),
        g.val ∈ memberList γ.val ↔ (e g).val ∈ memberList (f γ).val := by
  have hdis' : ∀ g h : A', Disjoint g.1.1.1 h.1.1.1 ↔
      Disjoint (e.symm g).1.1.1 (e.symm h).1.1.1 := by
    intro g h
    rw [hdis, e.apply_symm_apply, e.apply_symm_apply]
  let F : RColl A → RColl A' := fun γ => ⟨push e γ.val, push_mem hAh' e hdis γ.2⟩
  let G : RColl A' → RColl A := fun γ =>
    ⟨push e.symm γ.val, push_mem hAh e.symm hdis' γ.2⟩
  have GF : ∀ γ, G (F γ) = γ := fun γ =>
    Subtype.ext (push_symm_push hAh hAh' e.toEquiv hdis γ.2)
  have FG : ∀ γ, F (G γ) = γ := fun γ =>
    Subtype.ext (push_symm_push hAh' hAh e.toEquiv.symm hdis' γ.2)
  have mF : Measurable F :=
    ((measurable_push hA e e.measurable).comp measurable_subtype_coe).subtype_mk
  have mG : Measurable G :=
    ((measurable_push hA' e.symm e.symm.measurable).comp measurable_subtype_coe).subtype_mk
  refine ⟨⟨⟨F, G, GF, FG⟩, mF, mG⟩, ⟨mF, ?_⟩, ?_⟩
  · refine Measure.ext fun D hD => ?_
    change Measure.map F _ D = _
    have hR := measurableSet_RColl (budget := budget) hA
    have hR' := measurableSet_RColl (budget := budget') hA'
    have h1 : MeasurableSet (Subtype.val '' (F ⁻¹' D)) := hR.subtype_image (mF hD)
    have h2 : MeasurableSet (Subtype.val '' D) := hR'.subtype_image hD
    rw [Measure.map_apply mF hD, comap_subtype_coe_apply hR, comap_subtype_coe_apply hR',
      collectionReference_eq hprob hc hA hAh (Subtype.coe_image_subset _ _) h1,
      collectionReference_eq hprob' hc' hA' hAh' (Subtype.coe_image_subset _ _) h2]
    refine tsum_congr fun k => ?_
    congr 1
    have hm : ∀ {Z : Set (Collection rules budget)}, MeasurableSet Z →
        MeasurableSet {w : Fin k → Word rules (budget := budget) | Compat w ∧ toColl w ∈ Z} :=
      fun hZ => (measurableSet_compat k).inter (measurable_toColl k hZ)
    have hm' : MeasurableSet {w : Fin k → Word rules' (budget := budget') |
        Compat w ∧ toColl w ∈ Subtype.val '' D} :=
      (measurableSet_compat k).inter (measurable_toColl k h2)
    rw [pi_reference_tuple hprob hA k (hm h1), pi_reference_tuple hprob' hA' k hm']
    have := finite_wordReference (budget := budget) hprob
    have := finite_wordReference (budget := budget') hprob'
    have hf : IsFiniteMeasure ((wordReference (rules := rules) (budget := budget)).comap
        (Subtype.val : A → _)) := isFiniteMeasure_comap_val hA
    have hf' : IsFiniteMeasure ((wordReference (rules := rules') (budget := budget')).comap
        (Subtype.val : A' → _)) := isFiniteMeasure_comap_val hA'
    have hp := measurePreserving_pi (ι := Fin k)
      (fun _ => (wordReference (rules := rules) (budget := budget)).comap (Subtype.val : A → _))
      (fun _ => (wordReference (rules := rules') (budget := budget')).comap
        (Subtype.val : A' → _)) (fun _ => he)
    have hv : Measurable fun (w : Fin k → A') i => (w i).val :=
      Measurable.of_eval fun i =>
        measurable_subtype_coe.comp (measurable_pi_apply (X := fun _ : Fin k => A') i)
    rw [← hp.measure_preimage (hv hm').nullMeasurableSet]
    congr 1
    ext w
    change (Compat (fun i => (w i).val) ∧ toColl (fun i => (w i).val) ∈ _) ↔
      (Compat (fun i => (e (w i)).val) ∧ toColl (fun i => (e (w i)).val) ∈ _)
    have hcomp : Compat (fun i => (w i).val) ↔ Compat (fun i => (e (w i)).val) :=
      forall_congr' fun i => forall_congr' fun i' => imp_congr_right fun _ => hdis _ _
    rw [← hcomp]
    refine and_congr_right fun hw => ?_
    rw [← push_toColl hAh hAh' e hdis w hw]
    have hmem := toColl_mem hAh (fun i => (w i).2) hw
    constructor
    · rintro ⟨γ, hγ, h⟩
      refine ⟨F γ, hγ, ?_⟩
      change push e γ.val = _
      rw [h]
    · rintro ⟨γ', hγ', h⟩
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      have : F ⟨_, hmem⟩ = γ' := Subtype.ext h.symm
      change F ⟨_, hmem⟩ ∈ D
      rw [this]
      exact hγ'
  · intro γ g
    change _ ↔ (e g).val ∈ memberList (push e γ.val)
    rw [mem_memberList, mem_memberList]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨j', hj'⟩ := exists_lead (hAh' _ (e g).2)
      exact ⟨j', (push_eq_inr hAh' e hdis γ.2 _ _).2 ⟨⟨j, g, hj, rfl⟩, hj'⟩⟩
    · rintro ⟨j', hj'⟩
      obtain ⟨⟨j, g₀, hg₀, h0⟩, -⟩ := (push_eq_inr hAh' e hdis γ.2 _ _).1 hj'
      obtain rfl : g₀ = g := e.injective (Subtype.ext h0)
      exact ⟨j, hg₀⟩

end
end SigmaModel.HistoryRetainedMatch
