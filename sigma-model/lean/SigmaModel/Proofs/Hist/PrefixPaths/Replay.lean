module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Order
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer
public import SigmaModel.Proofs.Hist.SelectedMarks.Proof

/-! # Replay of a fractional prefix (P2:L1939–1949)

The trace code preserves the selected occurrences and the last occurrence.
Replay therefore gives the same state before the fractional move and reads the
same mark there.
-/

@[expose] public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist MeasureTheory HistoryPrefixEndpoints
open scoped ENNReal

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_positive_run (hr : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ)) :
    ∀ᵐ z ∂d.runLaw F, 0 < d.inWeight z.1 ∧ z.2.Valid ∧ z.2.1.1 = Finset.univ ∧
      0 < d.forwardDensity F z.1 z.2 := by
  open HistorySelectedMarks in
  have := isProbability_priority
  have hmark : ∀ s : Shape J d.budget, ∀ i,
      IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    fun s i => HistorySelectedMarks.isProbability_mref d hr.normalized (s.2.2 i)
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    infer_instance
  let ν : Measure d.Word := wordReference.restrict (HistorySelectedMarks.complete d)
  change ∀ᵐ z ∂(d.input.prod ν).withDensity
    (fun z => ENNReal.ofReal (d.forwardDensity F z.1 z.2)), _
  refine (ae_withDensity_iff (HistorySelectedMarks.measurable_forwardDensity d hr.normalized F)).2
    ?_
  have hi : ∀ᵐ r ∂d.input, 0 < d.inWeight r := by
    unfold StepData.input normalize
    refine Measure.ae_smul_measure ?_ _
    refine (ae_withDensity_iff (measurable_inWeight hr).ennreal_ofReal).2 ?_
    exact Filter.Eventually.of_forall fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  have h1 := (Measure.quasiMeasurePreserving_fst (ν := ν)).ae hi
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := d.input)).ae
    (ae_restrict_mem (μ := wordReference) (HistorySelectedMarks.measurableSet_complete d))
  filter_upwards [h1, h2] with z hz₁ hz₂ hz
  exact ⟨hz₁, hz₂.1, hz₂.2, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hz)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem fail_positive (hn : ∀ j, (d.rules j).Normalized)
    {g : d.Word} {r : State X Y n} {F : Finset (J × ℕ)}
    (h : 0 < d.forwardDensity F r g) (i : Fin g.1.2.1.val)
    {mark : (d.rules (g.attempt i).1).Mark} (hm : (g.attempt i).2 = some mark) :
    0 < (d.rules (g.attempt i).1).fail (runState r (g.attempts.take i.val), mark) := by
  have hnz := (ENNReal.ofReal_pos.mpr h).ne'
  rw [HistorySelectedMarks.forwardDensity_eq_prod d hn] at hnz
  have hfactor := fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  by_cases hi : d.index g i ∈ F
  · exact (hfactor (by simp [HistorySelectedMarks.fac, hi, hm])).elim
  · exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (by
      simpa only [HistorySelectedMarks.fac, hi, ite_false, hm] using hfactor))

/-- The final position in a nonempty request. -/
def lastSlot (ht : 1 ≤ t) : Fin t := ⟨t - 1, by omega⟩

/-- Endpoint of a recorded sequence, completing all but a fraction of the final move. -/
def fraction (q : Request (J := J) t) (ht : 1 ≤ t) (s : ℝ)
    (p : State X Y n × HistoryPrefixEndpoints.Marks d q) : State X Y n :=
  (d.rules (q (lastSlot ht)).1).path (p.2 (lastSlot ht)) s (state q (t - 1) p)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_fraction (hr : RuleProperties d C P c₀ cPath)
    (q : Request (J := J) t) (ht : 1 ≤ t) (s : ℝ) : Measurable (fraction (d := d) q ht s) := by
  have hm : Measurable (fun p : State X Y n × HistoryPrefixEndpoints.Marks d q =>
      p.2 (lastSlot ht)) := (measurable_pi_apply _).comp measurable_snd
  exact (hr.normalized (q (lastSlot ht)).1).2.2.2.2.2.2.1.comp
    (hm.prodMk (measurable_const.prodMk (measurable_state hr q (t - 1))))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem find_index (g : d.Word) (k : Fin g.1.2.1.val) (p : J × ℕ)
    (h : d.index g k = p) :
    (List.finRange g.1.2.1.val).find? (fun i => d.index g i = p) = some k := by
  cases hf : (List.finRange g.1.2.1.val).find? (fun i => d.index g i = p) with
  | none => exact False.elim ((List.find?_eq_none.mp hf) k (by simp) (decide_eq_true h))
  | some i =>
    have hi := List.find?_some hf
    exact congrArg some (index_injective g ((of_decide_eq_true hi).trans h.symm))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem decoded_attempt [∀ j, Nonempty (d.rules j).Mark]
    (q : Request (J := J) t) (g : d.Word) (i : Fin t) (k : Fin g.1.2.1.val)
    (h : d.index g k = q i) (hm : (g.attempt k).2.isSome = true) :
    (⟨(q i).1, some (decode q (fun a => d.readRequest (q a) g) i)⟩ : Attempt d.rules) =
      g.attempt k := by
  let v : TaggedMark d := ⟨(g.1.2.2 k).1, g.2.2 k⟩
  have hj : v.1 = (q i).1 := congrArg Prod.fst h
  have hh : v.2.getRight?.isSome = true := hm
  have hv : d.readRequest (q i) g = v := by
    unfold StepData.readRequest
    rw [find_index g k _ h]
  change _ = (⟨v.1, v.2.getRight?⟩ : Attempt d.rules)
  generalize v = v' at hj hh hv ⊢
  obtain ⟨l, m⟩ := v'
  change l = (q i).1 at hj
  subst l
  have hread : (fun a => d.readRequest (q a) g) i = ⟨(q i).1, m⟩ := hv
  unfold decode
  rw [hread]
  simp only [dite_true]
  cases m with
  | inl u => simp at hh
  | inr m => rfl

private def fractionalAttempt (a : Attempt d.rules) (s : ℝ)
    (r : State X Y n) : State X Y n :=
  match a.2 with
  | none => r
  | some mark => (d.rules a.1).path mark s r

private def positiveFailure (a : Attempt d.rules) (r : State X Y n) : Prop :=
  match a.2 with
  | none => False
  | some mark => 0 < (d.rules a.1).fail (r, mark)

private theorem last_of_membership {ι : Type*} [DecidableEq ι]
    {l k : List ι} {t : ℕ} (ht : 1 ≤ t) (hl : l.length = t) (hk : k.length = t)
    (hn : k.Nodup) (he : ∀ i, i ∈ k ↔ i ∈ l)
    (he' : ∀ i, i ∈ k.take (t - 1) ↔ i ∈ l.take (t - 1)) :
    getElem k (t - 1) (by omega) = getElem l (t - 1) (by omega) := by
  let a := getElem k (t - 1) (by omega)
  let b := getElem l (t - 1) (by omega)
  have split (v : List ι) (hv : v.length = t) :
      v = v.take (t - 1) ++ [getElem v (t - 1) (by omega)] := by
    rw [← List.take_succ_eq_append_getElem, show t - 1 + 1 = t by omega,
      List.take_of_length_le hv.le]
  have hna : a ∉ k.take (t - 1) := by
    have hn' := (List.nodup_append.mp ((split k hk) ▸ hn)).2.2
    exact fun ha => hn' a ha a (List.mem_singleton_self _) rfl
  have ha : a ∈ l := (he a).mp (List.getElem_mem (by omega))
  rw [split l hl, List.mem_append, List.mem_singleton] at ha
  exact ha.resolve_left (fun h => hna ((he' a).mpr h))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem request_index {g : d.Word} {sel : List (Fin g.1.2.1.val)}
    {q : Request (J := J) t} (h : sel.map (d.index g) = List.ofFn q) (i : Fin t) :
    d.index g (getElem sel i.val (by
      have hh := congrArg List.length h
      simp at hh
      omega)) = q i := by
  have hh := congrArg List.length h
  simp at hh
  have hi : i.val < (sel.map (d.index g)).length := by simp [hh]
  simpa using List.getElem_of_eq h hi

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem decoded_word [∀ j, Nonempty (d.rules j).Mark]
    {g : d.Word} {sel : List (Fin g.1.2.1.val)} {q : Request (J := J) t}
    (hc : ClosedSelection g.attempt sel) (h : sel.map (d.index g) = List.ofFn q) :
    word q (decode q fun i => d.readRequest (q i) g) = sel.map g.attempt := by
  have hl := congrArg List.length h
  simp at hl
  refine List.ext_getElem (by simp [word, hl]) fun a ha ha' => ?_
  have hat : a < t := by simpa [word] using ha
  simp only [word, List.getElem_ofFn, List.getElem_map]
  exact decoded_attempt q g ⟨a, hat⟩ _ (request_index h ⟨a, hat⟩)
    (hc.fails _ (List.getElem_mem (by simpa using ha')))

omit [DecidableEq X] [DecidableEq Y] in
private theorem replay_good [∀ j, Nonempty (d.rules j).Mark]
    (hr : RuleProperties d C P c₀ cPath) {g : d.Word} {r : State X Y n}
    {F : Finset (J × ℕ)} (hpos : 0 < d.forwardDensity F r g)
    {sel : List (Fin g.1.2.1.val)} {q : Request (J := J) t}
    (hc : ClosedSelection g.attempt sel) (h : sel.map (d.index g) = List.ofFn q)
    (hi : 0 < d.inWeight r) :
    (r, decode q fun i => d.readRequest (q i) g) ∈ good d q := by
  refine ⟨hi, ?_⟩
  intro i
  have hl := congrArg List.length h
  simp at hl
  let k := getElem sel i.val (by omega)
  have hk : k ∈ sel := List.getElem_mem (by omega)
  have hidx : sel.idxOf k = i.val := hc.nodup.idxOf_getElem _ _
  have hread := decoded_attempt q g i k (request_index h i) (hc.fails k hk)
  change positiveFailure (⟨(q i).1, some _⟩ : Attempt d.rules)
    (runState r ((word q (decode q fun i => d.readRequest (q i) g)).take i.val))
  rw [hread, decoded_word hc h, ← List.map_take, ← hidx]
  have hagree := agree_selected hr.locality hc r k hk
  cases hm : (g.attempt k).2 with
  | none =>
    have hfail := hc.fails k hk
    simp [hm] at hfail
  | some m =>
    simp only [positiveFailure, hm]
    rw [fail_congr hr.locality _ hagree m]
    exact fail_positive hr.normalized hpos k hm

omit [DecidableEq X] [DecidableEq Y] in
/-- Any canonical record of the occurrence trace gives a supported fractional replay. -/
theorem replay_fraction [∀ j, Nonempty (d.rules j).Mark]
    (hr : RuleProperties d C P c₀ cPath) {o : PrefixOrder d} {g : d.Word} {r : State X Y n}
    {F : Finset (J × ℕ)} (hpos : 0 < d.forwardDensity F r g) (hi : 0 < d.inWeight r)
    {j : J} (ht : 1 ≤ t) (ho : o.occurs d t j g)
    {q q' : Request (J := J) t} (hq : q ∈ records d j t) (hq' : q' ∈ records d j t)
    (h : ClosedSelection g.attempt ((o g j).take t)) (hlen : ((o g j).take t).length = t)
    (hqs : List.ofFn q = ((o g j).take t).map (d.index g))
    (hS : SameTrace d.rules q q') (s : ℝ) :
    let p := (r, decode q' fun i => d.readRequest (q' i) g)
    d.requested q' g ∧ p ∈ good d q' ∧ o.path d t j s (r, g) = (fraction q' ht s p).1 := by
  obtain ⟨sel', hc', hmem, htake, hq's⟩ := replay h hlen ht hq hq' hqs hS
  have hl' := congrArg List.length hq's
  simp at hl'
  refine ⟨fun i => ?_, replay_good hr hpos hc' hq's hi, ?_⟩
  · let k := getElem sel' i.val (by omega)
    exact ⟨k, request_index hq's i, hc'.fails k (List.getElem_mem (by omega))⟩
  obtain ⟨_, i, hget, _⟩ := ho
  obtain ⟨hlt, hi'⟩ := List.getElem?_eq_some_iff.mp hget
  have ha : getElem sel' (t - 1) (by omega) = i := by
    rw [last_of_membership ht hlen hl' hc'.nodup hmem htake, List.getElem_take, hi']
  let p := (r, decode q' fun i => d.readRequest (q' i) g)
  have he : state q' (t - 1) p = o.before d t j (r, g) := by
    unfold state PrefixOrder.before
    rw [decoded_word hc' hq's, ← List.map_take]
    have he := runState_selected_eq hr.locality (h.take (t - 1)) (hc'.take (t - 1)) htake r
    simpa only [List.take_take, min_eq_left (show t - 1 ≤ t by omega)] using he
  have hi'' : d.index g i = q' (lastSlot ht) := by
    have hh := request_index hq's (lastSlot ht)
    simpa only [lastSlot, ha] using hh
  have hm := decoded_attempt q' g (lastSlot ht) i hi''
    (hc'.fails i (ha ▸ List.getElem_mem (by omega)))
  change o.path d t j s (r, g) = (fraction q' ht s p).1
  have he' : o.path d t j s (r, g) =
      (fractionalAttempt (g.attempt i) s (o.before d t j (r, g))).1 := by
    cases hj : (g.attempt i).2 <;> simp [PrefixOrder.path, hget, fractionalAttempt, hj]
  rw [he']
  change _ = (fractionalAttempt
    (⟨(q' (lastSlot ht)).1, some (p.2 (lastSlot ht))⟩ : Attempt d.rules) s
      (state q' (t - 1) p)).1
  rw [he]
  exact congrArg (fun a => (fractionalAttempt a s (o.before d t j (r, g))).1) hm.symm

end
end SigmaModel.HistoryPrefixPaths


