module

public import SigmaModel.Proofs.Hist.RetainedMatch.Slots
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# HistoryRetainedMatch: the reference measure of collections (P2:L1931–1947)

On compatible collections whose members lie in a set of histories, the reference
measure is the sum over `k` of `1 / k!` times the image of the `k`-th power of
the reference measure of the words.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryInverseExists
open scoped ENNReal Nat

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

noncomputable section

section PiSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The product of the sums is the sum over the sets of occupied coordinates. -/
theorem pi_add_eq_sum (a b : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (a i)]
    [∀ i, IsFiniteMeasure (b i)] :
    Measure.pi (fun i => a i + b i) =
      ∑ T : Finset ι, Measure.pi (fun i => if i ∈ T then a i else b i) := by
  have hf : ∀ (T : Finset ι) i, IsFiniteMeasure (if i ∈ T then a i else b i) := by
    intro T i
    split_ifs <;> infer_instance
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.finsetSum_apply]
  simp only [Measure.add_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := hf T
  rw [Measure.pi_pi]
  have h : ∀ i, (if i ∈ T then a i else b i) (s i) = if i ∈ T then a i (s i) else b i (s i) := by
    intro i
    split_ifs <;> rfl
  simp only [h]
  rw [Finset.prod_ite, Finset.filter_univ_mem, Finset.filter_not, Finset.filter_univ_mem]

end PiSum

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget : ℕ}

open Classical in
/-- Place the words of an injective family into the slots named by `h`. -/
def place {k : ℕ} (h : Fin k → J) (w : Fin k → Word rules (budget := budget)) :
    Collection rules budget :=
  fun j => if H : ∃ i, h i = j then Sum.inr (w H.choose) else Sum.inl ()

omit [Fintype B] [Fintype J] in
theorem place_apply {k : ℕ} {h : Fin k → J} (hh : Injective h)
    (w : Fin k → Word rules (budget := budget)) (i : Fin k) :
    place h w (h i) = Sum.inr (w i) := by
  have H : ∃ i', h i' = h i := ⟨i, rfl⟩
  unfold place
  rw [dite_eq_left H, hh H.choose_spec]

omit [Fintype B] [Fintype J] in
theorem place_of_notMem {k : ℕ} {h : Fin k → J} (w : Fin k → Word rules (budget := budget))
    {j : J} (H : ¬∃ i, h i = j) : place h w j = Sum.inl () :=
  dite_eq_right H

omit [Fintype B] [Fintype J] in
theorem measurable_place {k : ℕ} (h : Fin k → J) :
    Measurable fun w : Fin k → Word rules (budget := budget) => place h w := by
  refine Measurable.of_eval fun j => ?_
  by_cases H : ∃ i, h i = j
  · have e : (fun w : Fin k → Word rules (budget := budget) => place h w j) =
        fun w => Sum.inr (w H.choose) := funext fun w => dite_eq_left H
    rw [e]
    exact measurable_inr.comp
      (measurable_pi_apply (X := fun _ : Fin k => Word rules (budget := budget)) _)
  · have e : (fun w : Fin k → Word rules (budget := budget) => place h w j) =
        fun _ => Sum.inl () := funext fun w => place_of_notMem w H
    rw [e]
    exact measurable_const

open Classical in
/-- The product measure with the coordinates of `T` occupied. -/
def occupied (κ : J → Measure (Word rules (budget := budget))) (T : Finset J) :
    Measure (Collection rules budget) :=
  Measure.pi fun j => if j ∈ T then (κ j).map Sum.inr else Measure.dirac (Sum.inl ())

omit [Fintype B] in
theorem map_place {k : ℕ} {h : Fin k → J} (hh : Injective h)
    (κ : J → Measure (Word rules (budget := budget))) [∀ j, IsFiniteMeasure (κ j)] :
    (Measure.pi fun i => κ (h i)).map (place h) = occupied κ (Finset.univ.image h) := by
  classical
  have hf : ∀ j : J, IsFiniteMeasure
      (if j ∈ Finset.univ.image h then (κ j).map Sum.inr
        else Measure.dirac (Sum.inl () : Unit ⊕ Word rules (budget := budget))) := by
    intro j
    split_ifs <;> infer_instance
  unfold occupied
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_place h) (MeasurableSet.univ_pi hs)]
  have hrest : ∀ j ∈ (Finset.univ.image h)ᶜ,
      (if j ∈ Finset.univ.image h then (κ j).map Sum.inr
        else Measure.dirac (Sum.inl ())) (s j) =
        (s j).indicator (1 : Unit ⊕ Word rules (budget := budget) → ℝ≥0∞) (Sum.inl ()) := by
    intro j hj
    rw [ite_eq_right (Finset.mem_compl.mp hj), Measure.dirac_apply' _ (hs j)]
  have hocc : ∀ i : Fin k,
      (if h i ∈ Finset.univ.image h then (κ (h i)).map Sum.inr
        else Measure.dirac (Sum.inl ())) (s (h i)) = κ (h i) (Sum.inr ⁻¹' s (h i)) := by
    intro i
    rw [ite_eq_left (Finset.mem_image_of_mem h (Finset.mem_univ i)),
      Measure.map_apply measurable_inr (hs (h i))]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image h), Finset.prod_image hh.injOn,
    Finset.prod_congr rfl hrest]
  simp only [hocc]
  by_cases H : ∀ j, (¬∃ i, h i = j) → Sum.inl () ∈ s j
  · have e : place h ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (Sum.inr ⁻¹' s (h i) : Set (Word rules (budget := budget))) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hw i
        rw [← place_apply hh w i]
        exact hw (h i)
      · intro hw j
        by_cases Hj : ∃ i, h i = j
        · obtain ⟨i, rfl⟩ := Hj
          rw [place_apply hh]
          exact hw i
        · rw [place_of_notMem w Hj]
          exact H j Hj
    rw [e, Measure.pi_pi, Finset.prod_eq_one (s := (Finset.univ.image h)ᶜ), mul_one]
    intro j hj
    rw [Set.indicator_of_mem]
    · rfl
    refine H j fun ⟨i, hi⟩ => Finset.mem_compl.mp hj ?_
    rw [← hi]
    exact Finset.mem_image_of_mem h (Finset.mem_univ i)
  · push Not at H
    obtain ⟨j, hj, hs'⟩ := H
    have e : place h ⁻¹' (Set.univ.pi s) =
        (∅ : Set (Fin k → Word rules (budget := budget))) := by
      refine Set.eq_empty_of_forall_notMem fun w hw => hs' ?_
      have := Set.mem_univ_pi.mp hw j
      rwa [place_of_notMem w (not_exists.mpr hj)] at this
    rw [e, measure_empty, Finset.prod_eq_zero (i := j) (s := (Finset.univ.image h)ᶜ), mul_zero]
    · refine Finset.mem_compl.mpr fun hm => ?_
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      exact hj i hi
    · exact Set.indicator_of_notMem hs' _

/-- The number of injective families with a given image of full size. -/
theorem card_fibre {k : ℕ} {T : Finset J} (hT : T.card = k) :
    ((Finset.univ.filter fun h : Fin k → J => Injective h).filter
      fun h => Finset.univ.image h = T).card = k ! := by
  have e : {h : Fin k → J // Injective h ∧ Finset.univ.image h = T} ≃ (Fin k ≃ T) :=
    { toFun := fun h => Equiv.ofBijective
        (fun i => ⟨h.1 i, Finset.ext_iff.1 h.2.2 _ |>.1
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
        (by
          refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => ?_, by simp [hT]⟩
          exact h.2.1 (congrArg Subtype.val hab))
      invFun := fun f => ⟨fun i => (f i).1, fun a b hab => f.injective (Subtype.ext hab), by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (f i).2
        · exact fun hx => ⟨f.symm ⟨x, hx⟩, by simp⟩⟩
      left_inv := fun h => rfl
      right_inv := fun f => Equiv.ext fun i => rfl }
  rw [Finset.filter_filter, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hT])), Fintype.card_fin]

variable {A : Set (Word rules (budget := budget))} {c : ℕ}
  {D : Set (Collection rules budget)}
  (ν : Measure (Word rules (budget := budget))) [IsFiniteMeasure ν]

omit [Fintype B] in
/-- One injective family gives the term of its image. -/
theorem occupied_eq_tuple (hA : MeasurableSet A) (hAh : ∀ g ∈ A, g.IsHistory c)
    (hD : D ⊆ RColl A) (hDm : MeasurableSet D) {k : ℕ} {h : Fin k → J} (hh : Injective h)
    (κ : J → Measure (Word rules (budget := budget))) [∀ j, IsFiniteMeasure (κ j)]
    (hκ : ∀ j, (κ j).restrict A = (ν.restrict A).restrict {g | Lead j g}) :
    occupied κ (Finset.univ.image h) D =
      Measure.pi (fun _ : Fin k => ν.restrict A)
        ({w | Compat w ∧ toColl w ∈ D} ∩ Set.univ.pi fun i => {g | Lead (h i) g}) := by
  have hL : ∀ j, MeasurableSet {g : Word rules (budget := budget) | Lead j g} := fun j =>
    measurableSet_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k
  have hE : MeasurableSet (place h ⁻¹' D : Set (Fin k → Word rules (budget := budget))) :=
    measurable_place h hDm
  have hsub : (place h ⁻¹' D : Set (Fin k → Word rules (budget := budget))) ⊆
      Set.univ.pi fun _ => A := by
    intro w hw i _
    exact ((hD hw).1 (h i) (w i) (place_apply hh w i)).1
  have hR : (Measure.pi fun i => κ (h i)).restrict (Set.univ.pi fun _ => A) =
      (Measure.pi fun _ : Fin k => ν.restrict A).restrict
        (Set.univ.pi fun i => {g | Lead (h i) g}) := by
    rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    simp only [hκ]
  have hset : (place h ⁻¹' D : Set (Fin k → Word rules (budget := budget))) ∩
        (Set.univ.pi fun i => {g | Lead (h i) g}) ∩ (Set.univ.pi fun _ => A) =
      {w | Compat w ∧ toColl w ∈ D} ∩ (Set.univ.pi fun i => {g | Lead (h i) g}) ∩
        (Set.univ.pi fun _ => A) := by
    ext w
    refine and_congr_left fun hwA => and_congr_left fun hwL => ?_
    have hwA' : ∀ i, w i ∈ A := fun i => hwA i trivial
    have hwL' : ∀ i, Lead (h i) (w i) := fun i => hwL i trivial
    have key : Compat w → toColl w = place h w := by
      intro hc
      have ht := toColl_eq_inr_iff (fun i => hAh _ (hwA' i)) hc
      have hr : ∀ j g, place h w j = Sum.inr g ↔ toColl w j = Sum.inr g := by
        intro j g
        rw [ht]
        constructor
        · intro hp
          by_cases Hj : ∃ i, h i = j
          · obtain ⟨i, rfl⟩ := Hj
            rw [place_apply hh] at hp
            obtain rfl := Sum.inr_injective hp
            exact ⟨⟨i, rfl⟩, hwL' i⟩
          · rw [place_of_notMem w Hj] at hp
            exact absurd hp Sum.inl_ne_inr
        · rintro ⟨⟨i, rfl⟩, hl⟩
          rw [hl.unique (hwL' i), place_apply hh]
      funext j
      rcases hp : place h w j with u | g
      · rcases ht' : toColl w j with v | g'
        · rfl
        · rw [(hr j g').2 ht'] at hp
          exact absurd hp Sum.inr_ne_inl
      · exact (hr j g).1 hp
    change place h w ∈ D ↔ Compat w ∧ toColl w ∈ D
    constructor
    · intro hp
      have hc : Compat w := fun i i' hne =>
        (hD hp).2 (h i) (h i') _ _ (hh.ne hne) (place_apply hh w i) (place_apply hh w i')
      exact ⟨hc, (key hc).symm ▸ hp⟩
    · rintro ⟨hc, hm⟩
      exact key hc ▸ hm
  have hpA : (Measure.pi fun _ : Fin k => ν.restrict A).restrict (Set.univ.pi fun _ => A) =
      Measure.pi fun _ : Fin k => ν.restrict A := by
    rw [Measure.restrict_pi_pi, Measure.restrict_restrict hA, Set.inter_self]
  have hAk : MeasurableSet (Set.univ.pi fun _ : Fin k => A) :=
    MeasurableSet.univ_pi fun _ => hA
  have hLk : MeasurableSet (Set.univ.pi fun i => {g : Word rules (budget := budget) |
      Lead (h i) g}) := MeasurableSet.univ_pi fun i => hL _
  rw [← map_place hh, Measure.map_apply (measurable_place h) hDm]
  calc (Measure.pi fun i => κ (h i)) (place h ⁻¹' D)
      = (Measure.pi fun i => κ (h i)).restrict (Set.univ.pi fun _ => A) (place h ⁻¹' D) := by
        rw [Measure.restrict_apply hE, Set.inter_eq_left.mpr hsub]
    _ = (Measure.pi fun _ : Fin k => ν.restrict A)
          (place h ⁻¹' D ∩ Set.univ.pi fun i => {g | Lead (h i) g}) := by
        rw [hR, Measure.restrict_apply hE]
    _ = _ := by
        conv_lhs => rw [← hpA]
        conv_rhs => rw [← hpA]
        rw [Measure.restrict_apply' hAk, Measure.restrict_apply' hAk, hset]

omit [Fintype B] in
/-- The `k`-th term. -/
theorem tuple_measure_eq (hA : MeasurableSet A) (hAh : ∀ g ∈ A, g.IsHistory c)
    (hD : D ⊆ RColl A) (hDm : MeasurableSet D) (k : ℕ)
    (κ : J → Measure (Word rules (budget := budget))) [∀ j, IsFiniteMeasure (κ j)]
    (hκ : ∀ j, (κ j).restrict A = (ν.restrict A).restrict {g | Lead j g}) :
    Measure.pi (fun _ : Fin k => ν.restrict A) {w | Compat w ∧ toColl w ∈ D} =
      (k ! : ℝ≥0∞) * ∑ T ∈ Finset.univ.powersetCard k, occupied κ T D := by
  classical
  set μ := Measure.pi (fun _ : Fin k => ν.restrict A) with hμ
  set E : Set (Fin k → Word rules (budget := budget)) := {w | Compat w ∧ toColl w ∈ D}
    with hEdef
  have hEm : MeasurableSet E :=
    (measurableSet_compat k).inter (measurable_toColl k hDm)
  let L : (Fin k → J) → Set (Fin k → Word rules (budget := budget)) := fun h =>
    Set.univ.pi fun i => {g | Lead (h i) g}
  have hLm : ∀ h, MeasurableSet (L h) := fun h => MeasurableSet.univ_pi fun i =>
    measurableSet_shape fun s => h i ∈ s.failures ∧ ∀ k ∈ s.failures, h i ≤ k
  have hdis : Pairwise (Disjoint on fun h => E ∩ L h) := by
    intro h h' hne
    refine Set.disjoint_left.mpr fun w hw hw' => hne (funext fun i => ?_)
    exact (hw.2 i trivial : Lead (h i) (w i)).unique (hw'.2 i trivial)
  have hae : ∀ᵐ w ∂μ, ∀ i, w i ∈ A := by
    have hpA : μ.restrict (Set.univ.pi fun _ => A) = μ := by
      rw [hμ, Measure.restrict_pi_pi, Measure.restrict_restrict hA, Set.inter_self]
    rw [← hpA]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin k => hA)] with w hw
    exact fun i => hw i trivial
  have hcov : μ E = μ (⋃ h, E ∩ L h) := by
    refine measure_congr ?_
    filter_upwards [hae] with w hw
    refine propext (show w ∈ E ↔ w ∈ ⋃ h, E ∩ L h from ⟨fun hE => ?_, fun h => ?_⟩)
    · choose h hh using fun i => exists_lead (hAh _ (hw i))
      exact Set.mem_iUnion.2 ⟨h, hE, fun i _ => hh i⟩
    · obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
      exact h.1
  have hzero : ∀ h : Fin k → J, ¬Injective h → μ (E ∩ L h) = 0 := by
    intro h hh
    obtain ⟨i, i', heq, hne⟩ := not_injective_iff.1 hh
    refine measure_mono_null (t := {w | ¬∀ i, w i ∈ A}) (fun w hw hwA => ?_) (ae_iff.1 hae)
    refine not_disjoint_of_lead (hAh _ (hwA i)) (hAh _ (hwA i')) (hw.2 i trivial) ?_
      (hw.1.1 i i' hne)
    rw [heq]
    exact hw.2 i' trivial
  rw [hcov, measure_iUnion hdis fun h => hEm.inter (hLm h), tsum_fintype,
    ← Finset.sum_filter_of_ne (p := Injective) fun h _ hne => by
      by_contra hh
      exact hne (hzero h hh)]
  have hterm : ∀ h ∈ Finset.univ.filter (fun h : Fin k → J => Injective h),
      μ (E ∩ L h) = occupied κ (Finset.univ.image h) D := by
    intro h hh
    exact (occupied_eq_tuple ν hA hAh hD hDm (Finset.mem_filter.mp hh).2 κ hκ).symm
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.powersetCard k)
      (g := fun h => Finset.univ.image h), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_congr rfl (g := fun _ => occupied κ T D), Finset.sum_const,
      card_fibre (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    intro h hh
    rw [(Finset.mem_filter.mp hh).2]
  · intro h hh
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hh).2, Finset.card_univ,
      Fintype.card_fin]

omit [Fintype B] in
/-- The reference measure of collections as a sum over families of words. -/
theorem collectionReference_eq (hprob : ∀ j, IsProbabilityMeasure (rules j).reference)
    {cap : ℕ} (hc : c ≤ cap) (hA : MeasurableSet A) (hAh : ∀ g ∈ A, g.IsHistory c)
    (hD : D ⊆ RColl A) (hDm : MeasurableSet D) :
    collectionReference (rules := rules) (budget := budget) cap D =
      ∑' k : ℕ, (k ! : ℝ≥0∞)⁻¹ *
        Measure.pi (fun _ : Fin k => (wordReference (rules := rules) (budget := budget)).restrict A)
          {w | Compat w ∧ toColl w ∈ D} := by
  classical
  have := finite_wordReference (budget := budget) hprob
  have := finite_historyReference (budget := budget) hprob cap
  set ν := (wordReference (rules := rules) (budget := budget)) with hν
  set H := historyReference (rules := rules) (budget := budget) cap with hH
  let κ : J → Measure (Word rules (budget := budget)) := fun j => H.restrict {g | Lead j g}
  have hAcap : A ⊆ {g | g.IsHistory cap} := fun g hg =>
    have h := hAh g hg
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hc⟩
  have hHA : H.restrict A = ν.restrict A := by
    rw [hH, historyReference, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAcap]
  have hκ : ∀ j, (κ j).restrict A = (ν.restrict A).restrict {g | Lead j g} := by
    intro j
    have hL : MeasurableSet {g : Word rules (budget := budget) | Lead j g} :=
      measurableSet_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k
    rw [← hHA, Measure.restrict_restrict hA, Measure.restrict_restrict hL, Set.inter_comm]
  have hvalid : D ⊆ {γ | Collection.Valid cap γ} := by
    intro γ hγ
    have h := hD hγ
    refine ⟨fun j g hg => ?_, h.2⟩
    obtain ⟨hgA, hl⟩ := h.1 j g hg
    exact ⟨hAcap hgA, hl⟩
  have h1 : collectionReference (rules := rules) (budget := budget) cap D =
      Measure.pi (fun j => (κ j).map Sum.inr + Measure.dirac (Sum.inl ())) D := by
    unfold collectionReference
    rw [Measure.restrict_apply hDm, Set.inter_eq_left.mpr hvalid]
    congr 2
    funext j
    exact add_comm _ _
  rw [h1, pi_add_eq_sum, Measure.finsetSum_apply, ← Finset.powerset_univ, Finset.sum_powerset]
  have hk : ∀ k : ℕ, (k ! : ℝ≥0∞)⁻¹ *
      Measure.pi (fun _ : Fin k => ν.restrict A) {w | Compat w ∧ toColl w ∈ D} =
      ∑ T ∈ Finset.univ.powersetCard k, occupied κ T D := by
    intro k
    rw [tuple_measure_eq ν hA hAh hD hDm k κ hκ, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast k.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  rw [tsum_congr hk, tsum_eq_sum (s := Finset.range (Finset.univ.card (α := J) + 1))]
  · rfl
  · intro k hk'
    rw [Finset.powersetCard_eq_empty.2, Finset.sum_empty]
    simpa [Nat.lt_succ_iff] using hk'

end
end SigmaModel.HistoryRetainedMatch
