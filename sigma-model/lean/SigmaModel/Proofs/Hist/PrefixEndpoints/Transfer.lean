module

public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Commute

/-!
# `HistoryPrefixEndpoints`: fixed selected data

P2:L1947–1962. For a fixed request the selected marks have their product law with
density at most `C ^ t`. The composition of the selected moves lowers the energy,
keeps the unaffected cutoffs and costs at most `C` per inverse Jacobian, which
bounds both endpoint marginals by omitted input measures.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryPrefixEndpoints

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {t : ℕ} {C c₀ cPath : ℝ} {P : ℕ}

/-- The marks of a request. -/
abbrev Marks (d : StepData X Y (Site R R) J n) (q : Request (J := J) t) :=
  (i : Fin t) → (d.rules (q i).1).Mark

noncomputable def markLaw (d : StepData X Y (Site R R) J n) (q : Request (J := J) t) :
    Measure (Marks d q) :=
  Measure.pi fun i => (d.rules (q i).1).reference

def word (q : Request (J := J) t) (μ : Marks d q) : List (Attempt d.rules) :=
  List.ofFn fun i => ⟨(q i).1, some (μ i)⟩

def state (q : Request (J := J) t) (k : ℕ) (p : State X Y n × Marks d q) : State X Y n :=
  runState p.1 ((word q p.2).take k)

/-- Input points and marks whose selected word is supported. -/
def good (d : StepData X Y (Site R R) J n) (q : Request (J := J) t) :
    Set (State X Y n × Marks d q) :=
  {p | 0 < d.inWeight p.1 ∧ ∀ i : Fin t, 0 < (d.rules (q i).1).fail (state q i p, p.2 i)}

/-- Read a typed mark from a tagged one. -/
noncomputable def decode [∀ j, Nonempty (d.rules j).Mark] (q : Request (J := J) t)
    (M : Fin t → TaggedMark d) : Marks d q :=
  fun i =>
    if h : (M i).1 = (q i).1 then
      Sum.elim (fun _ => Classical.choice inferInstance) id (h ▸ (M i).2)
    else Classical.choice inferInstance

private theorem measurable_sigma_elim {ι γ : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [MeasurableSpace γ] (f : Sigma β → γ) (h : ∀ i, Measurable fun x => f ⟨i, x⟩) :
    Measurable f := fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => h i hs

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_decode [∀ j, Nonempty (d.rules j).Mark] (q : Request (J := J) t) :
    Measurable (decode (d := d) q) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable fun M : TaggedMark d =>
      if h : M.1 = (q i).1 then
        Sum.elim (fun _ => Classical.choice inferInstance) id (h ▸ M.2)
      else (Classical.choice inferInstance : (d.rules (q i).1).Mark) := by
    refine measurable_sigma_elim _ fun j => ?_
    by_cases hj : j = (q i).1
    · subst hj
      simp only [dite_true]
      exact Measurable.sumElim measurable_const measurable_id
    · simp only [dite_eq_right hj]
      exact measurable_const
  exact h.comp (measurable_pi_apply i)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem decode_tag [∀ j, Nonempty (d.rules j).Mark] (q : Request (J := J) t)
    (M : Fin t → TaggedMark d) (μ : Marks d q)
    (h : ∀ i, M i = ⟨(q i).1, Sum.inr (μ i)⟩) : decode q M = μ := by
  funext i
  unfold decode
  rw [h i]
  simp

omit [DecidableEq X] [DecidableEq Y] in
theorem isProbability_markLaw (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t) :
    IsProbabilityMeasure (markLaw d q) := by
  have : ∀ i, IsProbabilityMeasure (d.rules (q i).1).reference :=
    fun i => (hr.normalized _).1
  unfold markLaw
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem nonempty_mark (hr : RuleProperties d C P c₀ cPath) (j : J) :
    Nonempty (d.rules j).Mark := by
  have := (hr.normalized j).1
  exact nonempty_of_isProbabilityMeasure (d.rules j).reference

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurable_run (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (l : List (Fin t)) (h : State X Y n × Marks d q → State X Y n) (hh : Measurable h) :
    Measurable fun p =>
      runState (h p) (l.map fun i => (⟨(q i).1, some (p.2 i)⟩ : Attempt d.rules)) := by
  induction l generalizing h with
  | nil => exact hh
  | cons a l ih =>
    refine ih (fun p => (d.rules (q a).1).map (p.2 a) (h p)) ?_
    have hm := (hr.normalized (q a).1).2.2.2.2.1
    exact hm.comp (((measurable_pi_apply a).comp measurable_snd).prodMk hh)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_state (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (k : ℕ) : Measurable (state (d := d) q k) := by
  have e : state (d := d) q k = fun p => runState p.1
      (((List.finRange t).take k).map fun i => (⟨(q i).1, some (p.2 i)⟩ : Attempt d.rules)) := by
    funext p
    unfold state word
    rw [List.ofFn_eq_map, List.map_take]
  rw [e]
  exact measurable_run hr q _ _ measurable_fst

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_inWeight (hr : RuleProperties d C P c₀ cPath) : Measurable d.inWeight := by
  classical
  unfold StepData.inWeight
  refine Measurable.ite hr.domains.1.measurableSet ?_ measurable_const
  exact (Real.measurable_exp.comp (hr.energy.1.const_mul _)).mul
    (Finset.measurable_prod _ fun z _ => (hr.cutoff z).1)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_good (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t) :
    MeasurableSet (good d q) := by
  have e : good d q = {p | 0 < d.inWeight p.1} ∩
      ⋂ i : Fin t, {p | 0 < (d.rules (q i).1).fail (state q i p, p.2 i)} := by
    ext p
    simp [good]
  rw [e]
  refine (measurableSet_lt measurable_const
    ((measurable_inWeight hr).comp measurable_fst)).inter (MeasurableSet.iInter fun i => ?_)
  refine measurableSet_lt measurable_const ?_
  exact (hr.normalized (q i).1).2.2.2.1.comp
    ((measurable_state hr q i).prodMk ((measurable_pi_apply i).comp measurable_snd))

instance isFinite_input (d : StepData X Y (Site R R) J n) : IsFiniteMeasure d.input := by
  unfold StepData.input
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of the input and the selected marks, P2:L1947. -/
theorem law_le [∀ j, Nonempty (d.rules j).Mark] (hr : RuleProperties d C P c₀ cPath)
    (F : Finset (J × ℕ)) (q : Request (J := J) t)
    (hmeas : Measurable (fun z : State X Y n × d.Word =>
      (z.1, fun i => d.readRequest (q i) z.2)))
    (hlaw : d.requestLaw F q ≤
      ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)))
    (E : Set (State X Y n × d.Word)) (hE : E ⊆ {z | d.requested q z.2})
    (W : Set (State X Y n × Marks d q)) (hW : MeasurableSet W)
    (Λ : State X Y n × d.Word → State X Y n × Marks d q)
    (hΛ : Λ = fun z => (z.1, decode q fun i => d.readRequest (q i) z.2))
    (hEW : ∀ z ∈ E, Λ z ∈ W) :
    ((d.runLaw F).restrict E).map Λ ≤
      ENNReal.ofReal (C ^ t) • (d.input.prod (markLaw d q)).restrict W := by
  have := isProbability_markLaw hr q
  have hdec := measurable_decode (d := d) q
  have htag : ∀ i : Fin t, Measurable (fun mark : (d.rules (q i).1).Mark =>
      (⟨(q i).1, Sum.inr mark⟩ : TaggedMark d)) := by
    intro i
    have h1 : Measurable
        (Sigma.mk (β := fun j => Unit ⊕ (d.rules j).Mark) (q i).1) := by
      intro s hs
      exact MeasurableSpace.measurableSet_iInf.mp hs (q i).1
    exact h1.comp measurable_inr
  have href : (d.requestReference q).map (decode q) = markLaw d q := by
    have : ∀ i : Fin t, IsProbabilityMeasure (d.rules (q i).1).reference :=
      fun i => (hr.normalized _).1
    have : ∀ i : Fin t, IsProbabilityMeasure ((d.rules (q i).1).reference.map
        (fun mark => (⟨(q i).1, Sum.inr mark⟩ : TaggedMark d))) :=
      fun i => ⟨by rw [Measure.map_apply (htag i) MeasurableSet.univ]; simp⟩
    have e : d.requestReference q = (markLaw d q).map
        (fun μ i => (⟨(q i).1, Sum.inr (μ i)⟩ : TaggedMark d)) :=
      (Measure.pi_map_pi fun i => (htag i).aemeasurable).symm
    have hι : Measurable (fun (μ : Marks d q) i =>
        (⟨(q i).1, Sum.inr (μ i)⟩ : TaggedMark d)) :=
      measurable_pi_iff.mpr fun i => (htag i).comp (measurable_pi_apply i)
    rw [e, Measure.map_map hdec hι]
    have : (decode q ∘ fun (μ : Marks d q) i =>
        (⟨(q i).1, Sum.inr (μ i)⟩ : TaggedMark d)) = id := by
      funext μ
      exact decode_tag q _ μ fun i => rfl
    rw [this, Measure.map_id]
  have hΛm : Measurable Λ := by
    rw [hΛ]
    exact (measurable_fst.comp hmeas).prodMk (hdec.comp (measurable_snd.comp hmeas))
  have h1 : ((d.runLaw F).restrict E).map Λ ≤
      (d.requestLaw F q).map (Prod.map id (decode q)) := by
    have e : (d.requestLaw F q).map (Prod.map id (decode q)) =
        ((d.runLaw F).restrict {z | d.requested q z.2}).map Λ := by
      unfold StepData.requestLaw
      rw [Measure.map_map (measurable_id.prodMap hdec) hmeas, hΛ]
      rfl
    rw [e]
    exact Measure.map_mono (Measure.restrict_mono hE le_rfl) hΛm
  have h2 : ((d.runLaw F).restrict E).map Λ ≤
      ENNReal.ofReal (C ^ t) • d.input.prod (markLaw d q) := by
    refine h1.trans ((Measure.map_mono hlaw (measurable_id.prodMap hdec)).trans_eq ?_)
    have : SFinite (d.requestReference q) := by
      have : ∀ i : Fin t, IsProbabilityMeasure (d.rules (q i).1).reference :=
        fun i => (hr.normalized _).1
      have : ∀ i : Fin t, IsProbabilityMeasure ((d.rules (q i).1).reference.map
          (fun mark => (⟨(q i).1, Sum.inr mark⟩ : TaggedMark d))) :=
        fun i => ⟨by rw [Measure.map_apply (htag i) MeasurableSet.univ]; simp⟩
      unfold StepData.requestReference
      infer_instance
    rw [Measure.map_smul _ (measurable_id.prodMap hdec).aemeasurable,
      ← Measure.map_prod_map _ _ measurable_id hdec, Measure.map_id, href]
  have h3 : (((d.runLaw F).restrict E).map Λ).restrict W =
      ((d.runLaw F).restrict E).map Λ := by
    rw [Measure.restrict_map hΛm hW, Measure.restrict_restrict (hΛm hW),
      Set.inter_eq_right.mpr (show E ⊆ Λ ⁻¹' W from hEW)]
  rw [← h3, ← Measure.restrict_smul]
  exact Measure.restrict_mono le_rfl h2

/-- The density of the omitted input measure before the fine projection. -/
noncomputable def omittedDensity (d : StepData X Y (Site R R) J n) (D : Finset X)
    (r : State X Y n) : ℝ := by
  classical
  exact if r ∈ d.chart then
    Real.exp (-d.b * d.energy r) *
      (∏ x : X, if x ∈ D then (if d.cutoff (Sum.inl x) r < 1 then 1 else 0)
        else d.cutoff (Sum.inl x) r) *
      (∏ y : Y, d.cutoff (Sum.inr y) r) / (∫ r, d.inWeight r ∂d.area)
    else 0

omit [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem omittedInput_eq (d : StepData X Y (Site R R) J n) (D : Finset X) :
    d.omittedInput D =
      (d.area.withDensity fun r => ENNReal.ofReal (omittedDensity d D r)).map Prod.fst := by
  unfold StepData.omittedInput omittedDensity
  rfl

/-- The fine sites whose cutoffs a request can change. -/
noncomputable def affected (d : StepData X Y (Site R R) J n) (q : Request (J := J) t) :
    Finset X := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ i : Fin t, (d.cutoffPatch (Sum.inl x) ∩ (d.rules (q i).1).moving).Nonempty

omit [DecidableEq Y] in
theorem card_affected (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t) :
    (affected d q).card ≤ t * ⌊C⌋₊ := by
  classical
  let A : Fin t → Finset X := fun i => Finset.univ.filter fun x =>
    (d.cutoffPatch (Sum.inl x) ∩ (d.rules (q i).1).moving).Nonempty
  have hsub : affected d q ⊆ Finset.univ.biUnion A := by
    intro x hx
    unfold affected at hx
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hA : ∀ i ∈ Finset.univ, (A i).card ≤ ⌊C⌋₊ := by
    intro i _
    refine Nat.le_floor ?_
    refine le_trans ?_ (hr.cutoffCount (q i).1)
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn Sum.inl (fun x hx => ?_)
      Sum.inl_injective.injOn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hA).trans ?_
  simp

/-- The affected cutoffs which are below one at a state. -/
noncomputable def omissions (d : StepData X Y (Site R R) J n) (q : Request (J := J) t)
    (k : ℕ) (p : State X Y n × Marks d q) : Finset X := by
  classical
  exact (affected d q).filter fun x => d.cutoff (Sum.inl x) (state q k p) < 1

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem omissions_subset (q : Request (J := J) t) (k : ℕ) (p : State X Y n × Marks d q) :
    omissions d q k p ⊆ affected d q := by
  unfold omissions
  exact Finset.filter_subset _ _

omit [DecidableEq Y] in
theorem measurableSet_omissions (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (k : ℕ) (D : Finset X) : MeasurableSet {p | omissions d q k p = D} := by
  classical
  have e : {p | omissions d q k p = D} = ⋂ x : X,
      {p | (x ∈ affected d q ∧ d.cutoff (Sum.inl x) (state q k p) < 1) ↔ x ∈ D} := by
    ext p
    simp [omissions, Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  have h : MeasurableSet {p : State X Y n × Marks d q |
      x ∈ affected d q ∧ d.cutoff (Sum.inl x) (state q k p) < 1} :=
    (MeasurableSet.const _).inter (measurableSet_lt
      ((hr.cutoff _).1.comp (measurable_state hr q k)) measurable_const)
  by_cases hx : x ∈ D
  · simpa only [hx, iff_true] using h
  · simp only [hx, iff_false]
    exact h.compl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem support_of_pos (j : J) {r : State X Y n} {mark : (d.rules j).Mark}
    (h : 0 < (d.rules j).fail (r, mark)) : (r, mark) ∈ (d.rules j).support :=
  subset_closure h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem state_succ (q : Request (J := J) t) (k : ℕ) (hk : k < t)
    (p : State X Y n × Marks d q) :
    state q (k + 1) p = (d.rules (q ⟨k, hk⟩).1).map (p.2 ⟨k, hk⟩) (state q k p) := by
  have hl : k < (word q p.2).length := by simpa [word] using hk
  unfold state runState
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have e : getElem (word q p.2) k hl = ⟨(q ⟨k, hk⟩).1, some (p.2 ⟨k, hk⟩)⟩ := by
    simp [word]
  rw [e]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Selected words run inside the running domain. -/
theorem state_running (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    {p : State X Y n × Marks d q} (hp : p ∈ good d q) (k : ℕ) (hk : k ≤ t) :
    state q k p ∈ d.running := by
  have hlen : (word q p.2).length = t := by simp [word]
  have hsupp : SupportedWord p.1 (word q p.2) := by
    intro a
    have ha : a.val < t := lt_of_lt_of_eq a.isLt hlen
    have e : getElem (word q p.2) a.val a.isLt =
        ⟨(q ⟨a.val, ha⟩).1, some (p.2 ⟨a.val, ha⟩)⟩ := by
      unfold word
      rw [List.getElem_ofFn]
    change Supported (getElem (word q p.2) a.val a.isLt)
      (runState p.1 ((word q p.2).take a.val))
    rw [e]
    exact support_of_pos _ (hp.2 ⟨a.val, ha⟩)
  exact (hr.runCount p.1 (subset_closure hp.1) _ hsupp).1 k (hlen.symm ▸ hk)

omit [DecidableEq X] [DecidableEq Y] in
/-- Energy drops and monotone noise cutoffs along a selected word. -/
theorem state_descent (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    {p : State X Y n × Marks d q} (hp : p ∈ good d q) (k : ℕ) (hk : k ≤ t) :
    d.energy (state q k p) ≤ d.energy p.1 - k * c₀ ∧
      ∀ y, d.cutoff (Sum.inr y) p.1 ≤ d.cutoff (Sum.inr y) (state q k p) := by
  induction k with
  | zero =>
    have e : state q 0 p = p.1 := by simp [state, runState]
    simp [e]
  | succ k ih =>
    have hk' : k < t := hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hch : state q k p ∈ d.chart :=
      hr.domains.2.2.2.2.1 (state_running hr q hp k (by omega))
    have hs := support_of_pos _ (hp.2 ⟨k, hk'⟩)
    have hdesc := (hr.descent _ _ _ hs (Or.inl hch)).2.2
    have hnoise := (hr.noiseMonotone _ _ _ hs hch).1
    rw [state_succ q k hk']
    refine ⟨?_, fun y => (h2 y).trans (hnoise y)⟩
    push_cast
    linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- Cutoffs away from the affected sites are unchanged. -/
theorem state_cutoff (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (p : State X Y n × Marks d q) (k : ℕ) {x : X} (hx : x ∉ affected d q) :
    d.cutoff (Sum.inl x) (state q k p) = d.cutoff (Sum.inl x) p.1 := by
  refine hr.cutoffLocal _ _ _ fun w hw => ?_
  refine runState_of_not_writes hr.locality _ _ fun a ha haw => hx ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha)
  classical
  unfold affected
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, d.blockOf w, ?_⟩
  exact Finset.mem_inter.mpr ⟨hw, haw.2⟩

omit [DecidableEq Y] in
private theorem pointwise (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    {p : State X Y n × Marks d q} (hp : p ∈ good d q) (k : ℕ) (hk : k ≤ t)
    (hk1 : t - 1 ≤ k) :
    d.inWeight p.1 / (∫ r, d.inWeight r ∂d.area) ≤
      Real.exp (-(d.b * c₀ * (t - 1 : ℕ))) *
        omittedDensity d (omissions d q k p) (state q k p) := by
  classical
  have hZ := hr.normalizer.2
  have hc : p.1 ∈ d.chart := by
    have h := hp.1
    unfold StepData.inWeight at h
    split_ifs at h with hc
    · exact hc
    · exact absurd h (lt_irrefl _)
  have hck : state q k p ∈ d.chart :=
    hr.domains.2.2.2.2.1 (state_running hr q hp k hk)
  obtain ⟨hE, hN⟩ := state_descent hr q hp k hk
  have hb : 0 ≤ d.b := zero_le_one.trans hr.positive.2.1
  have hc₀ := hr.positive.2.2.1
  have hexp : Real.exp (-d.b * d.energy p.1) ≤
      Real.exp (-(d.b * c₀ * (t - 1 : ℕ))) * Real.exp (-d.b * d.energy (state q k p)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ((t - 1 : ℕ) : ℝ) * c₀ ≤ (k : ℝ) * c₀ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1) hc₀.le
    have h2 := mul_le_mul_of_nonneg_left (show d.energy (state q k p) +
      ((t - 1 : ℕ) : ℝ) * c₀ ≤ d.energy p.1 by linarith) hb
    nlinarith
  have h01 : ∀ z r, 0 ≤ d.cutoff z r ∧ d.cutoff z r ≤ 1 := fun z r => (hr.cutoff z).2.2 r
  have hfine : ∏ x : X, d.cutoff (Sum.inl x) p.1 ≤
      ∏ x : X, if x ∈ omissions d q k p then
        (if d.cutoff (Sum.inl x) (state q k p) < 1 then (1 : ℝ) else 0)
        else d.cutoff (Sum.inl x) (state q k p) := by
    refine Finset.prod_le_prod₀ (fun x _ => (h01 _ _).1) fun x _ => ?_
    split_ifs with hD h1
    · exact (h01 _ _).2
    · unfold omissions at hD
      exact absurd (Finset.mem_filter.mp hD).2 h1
    · by_cases hx : x ∈ affected d q
      · have : ¬ d.cutoff (Sum.inl x) (state q k p) < 1 := by
          intro h
          apply hD
          unfold omissions
          exact Finset.mem_filter.mpr ⟨hx, h⟩
        exact (h01 _ _).2.trans (not_lt.mp this)
      · rw [state_cutoff hr q p k hx]
  have hnoise : ∏ y : Y, d.cutoff (Sum.inr y) p.1 ≤
      ∏ y : Y, d.cutoff (Sum.inr y) (state q k p) :=
    Finset.prod_le_prod₀ (fun y _ => (h01 _ _).1) fun y _ => hN y
  have hw : d.inWeight p.1 = Real.exp (-d.b * d.energy p.1) *
      (∏ x : X, d.cutoff (Sum.inl x) p.1) * ∏ y : Y, d.cutoff (Sum.inr y) p.1 := by
    unfold StepData.inWeight
    rw [ite_eq_left hc, Fintype.prod_sum_type, mul_assoc]
  unfold omittedDensity
  rw [ite_eq_left hck, hw, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  simp only [← mul_assoc]
  have hf0 : 0 ≤ ∏ x : X, d.cutoff (Sum.inl x) p.1 :=
    Finset.prod_nonneg fun x _ => (h01 _ _).1
  refine mul_le_mul (mul_le_mul hexp hfine hf0 (by positivity)) hnoise
    (Finset.prod_nonneg fun y _ => (h01 _ _).1) (mul_nonneg (by positivity) ?_)
  exact hf0.trans hfine

omit [DecidableEq X] [DecidableEq Y] in
private theorem area_run_le (hr : RuleProperties d C P c₀ cPath) (l : List (Attempt d.rules)) :
    Measurable (fun r : State X Y n => runState r l) ∧
      d.area.map (fun r => runState r l) ≤ ENNReal.ofReal (C ^ l.length) • d.area := by
  have hC : 1 ≤ C := hr.positive.1
  have hstep : ∀ a : Attempt d.rules, Measurable (attemptMap a) ∧
      d.area.map (attemptMap a) ≤ ENNReal.ofReal C • d.area := by
    rintro ⟨j, o⟩
    cases o with
    | none =>
      refine ⟨measurable_id, ?_⟩
      change d.area.map id ≤ _
      rw [Measure.map_id]
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hC)
    | some mark =>
      have hm := (hr.normalized j).2.2.2.2.1
      refine ⟨hm.comp (measurable_const.prodMk measurable_id), ?_⟩
      change d.area.map ((d.rules j).map mark) ≤ _
      rw [(hr.jacobian j mark).2.1, ← withDensity_const]
      exact withDensity_mono (Filter.Eventually.of_forall fun r =>
        ENNReal.ofReal_le_ofReal ((hr.jacobian j mark).2.2 r).2)
  induction l with
  | nil =>
    refine ⟨measurable_id, ?_⟩
    change d.area.map id ≤ _
    simp
  | cons a l ih =>
    have e : (fun r : State X Y n => runState r (a :: l)) =
        (fun r => runState r l) ∘ attemptMap a := rfl
    rw [e]
    refine ⟨ih.1.comp (hstep a).1, ?_⟩
    rw [← Measure.map_map ih.1 (hstep a).1]
    refine (Measure.map_mono (hstep a).2 ih.1).trans ?_
    rw [Measure.map_smul _ ih.1.aemeasurable, List.length_cons, pow_succ',
      ENNReal.ofReal_mul (zero_le_one.trans hC), ← smul_smul]
    refine Measure.le_iff.mpr fun s hs => ?_
    simp only [Measure.smul_apply (ENNReal.ofReal C), smul_eq_mul]
    exact mul_le_mul_right (ih.2 s) _

omit [DecidableEq X] [DecidableEq Y] in
private theorem input_le (hr : RuleProperties d C P c₀ cPath)
    {S : Set (State X Y n)} (hS : MeasurableSet S) :
    d.input S = ∫⁻ r in S, ENNReal.ofReal
      (d.inWeight r / (∫ r, d.inWeight r ∂d.area)) ∂d.area := by
  have hZ := hr.normalizer.2
  have h0 : ∀ r, 0 ≤ d.inWeight r := by
    intro r
    unfold StepData.inWeight
    split_ifs
    · exact mul_nonneg (Real.exp_nonneg _)
        (Finset.prod_nonneg fun z _ => ((hr.cutoff z).2.2 r).1)
    · exact le_rfl
  have htot : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hr.normalizer.1 (Filter.Eventually.of_forall h0)]
  have hm : Measurable fun r => ENNReal.ofReal (d.inWeight r) :=
    ENNReal.measurable_ofReal.comp (measurable_inWeight hr)
  unfold StepData.input SigmaModel.normalize
  rw [Measure.smul_apply, smul_eq_mul, htot, withDensity_apply _ hS,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun r => ?_
  rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]

instance sfinite_area (d : StepData X Y (Site R R) J n) [NeZero n] : SFinite d.area := by
  have := isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold StepData.area productUnif
  infer_instance

omit [DecidableEq Y] in
/-- One endpoint marginal of fixed data, P2:L1957–1961. -/
theorem marginal_le [NeZero n] (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (U : Set (Config X n)) (hU : MeasurableSet U) (hrun : Prod.fst '' d.running ⊆ U)
    (k : ℕ) (hk : k ≤ t) (hk1 : t - 1 ≤ k) (D : Finset X)
    (W : Set (State X Y n × Marks d q)) (hW : MeasurableSet W)
    (hWg : ∀ p ∈ W, p ∈ good d q ∧ omissions d q k p = D) :
    ((d.input.prod (markLaw d q)).restrict W).map (fun p => (state q k p).1) ≤
      ENNReal.ofReal (Real.exp (-(d.b * c₀ * (t - 1 : ℕ))) * C ^ k) •
        d.omittedInputOn U D := by
  classical
  have := isProbability_markLaw hr q
  have hm : Measurable (fun p : State X Y n × Marks d q => (state q k p).1) :=
    measurable_fst.comp (measurable_state hr q k)
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.smul_apply, smul_eq_mul]
  have hS : MeasurableSet ((fun p => (state q k p).1) ⁻¹' A ∩ W) := (hm hA).inter hW
  rw [Measure.prod_apply_symm hS]
  let dens : State X Y n → ℝ≥0∞ := fun r => ENNReal.ofReal (omittedDensity d D r)
  have hdens : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold omittedDensity
    refine Measurable.ite hr.domains.1.measurableSet ?_ measurable_const
    refine (((Real.measurable_exp.comp (hr.energy.1.const_mul _)).mul
      (Finset.measurable_prod _ fun x _ => ?_)).mul
      (Finset.measurable_prod _ fun y _ => (hr.cutoff _).1)).div_const _
    by_cases hx : x ∈ D
    · simp only [ite_eq_left hx]
      exact Measurable.ite (measurableSet_lt (hr.cutoff _).1 measurable_const)
        measurable_const measurable_const
    · simp only [ite_eq_right hx]
      exact (hr.cutoff _).1
  let B : Set (State X Y n) := Prod.fst ⁻¹' (A ∩ U)
  have hB : MeasurableSet B := measurable_fst (hA.inter hU)
  have hout : d.omittedInputOn U D A = ∫⁻ r in B, dens r ∂d.area := by
    unfold StepData.omittedInputOn
    rw [Measure.restrict_apply hA, omittedInput_eq,
      Measure.map_apply measurable_fst (hA.inter hU), withDensity_apply _ hB]
  let e := Real.exp (-(d.b * c₀ * (t - 1 : ℕ)))
  have hfix : ∀ μ : Marks d q, d.input ((fun r => (r, μ)) ⁻¹'
      ((fun p => (state q k p).1) ⁻¹' A ∩ W)) ≤
      ENNReal.ofReal (e * C ^ k) * d.omittedInputOn U D A := by
    intro μ
    set S := (fun r : State X Y n => (r, μ)) ⁻¹' ((fun p => (state q k p).1) ⁻¹' A ∩ W)
      with hSdef
    have hSm : MeasurableSet S := measurable_prodMk_right hS
    let l := (word q μ).take k
    have hl : l.length = k := by
      simp only [l, word, List.length_take, List.length_ofFn]
      omega
    obtain ⟨hTm, hT⟩ := area_run_le hr l
    have hF : Measurable (B.indicator dens) := hdens.indicator hB
    rw [input_le hr hSm, hout]
    have h1 : ∫⁻ r in S, ENNReal.ofReal
          (d.inWeight r / (∫ r, d.inWeight r ∂d.area)) ∂d.area ≤
        ∫⁻ r, ENNReal.ofReal e * B.indicator dens (runState r l) ∂d.area := by
      rw [← lintegral_indicator hSm]
      refine lintegral_mono fun r => ?_
      by_cases hr' : r ∈ S
      · rw [Set.indicator_of_mem hr']
        have hmem : (state q k (r, μ)).1 ∈ A ∧ (r, μ) ∈ W := hr'
        obtain ⟨hg, ho⟩ := hWg _ hmem.2
        have hrB : runState r l ∈ B :=
          ⟨hmem.1, hrun ⟨_, state_running hr q hg k hk, rfl⟩⟩
        rw [Set.indicator_of_mem hrB, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := pointwise hr q hg k hk hk1
        rwa [ho] at this
      · rw [Set.indicator_of_notMem hr']
        exact zero_le
    refine h1.trans ?_
    have hC : 0 ≤ C := zero_le_one.trans hr.positive.1
    have hFT : Measurable fun r => B.indicator dens (runState r l) := hF.comp hTm
    rw [lintegral_const_mul (ENNReal.ofReal e) hFT,
      ← lintegral_map hF hTm, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono' hT le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, hl, lintegral_indicator hB, smul_eq_mul]
  refine (lintegral_mono hfix).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end SigmaModel.HistoryPrefixEndpoints
