module

public import SigmaModel.Proofs.Hist.ForcedLast.Word
public import SigmaModel.Proofs.Hist.ForcedLast.Reference

/-!
# The pointwise density of a full valid run, for `HistoryForcedLast.Stmt`
(P2:L1787–1800, L1839–1864, L1883–1890).

At a final state on the output domain, the Jacobian times the input weight times
the non-last densities of a full valid word is the energy factor times the weight
of its collection.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryForcedLast

noncomputable section

set_option linter.unusedSectionVars false

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

theorem map_letter (g : d.Word) (hv : g.Valid) : g.attempts.map letter = shapeWord g.1 := by
  have hf := ((valid_iff g).1 hv).2.1
  unfold Hist.Word.attempts shapeWord
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext rfl (hf i))

theorem greedy_word (g : d.Word) (hv : g.Valid) (hu : g.1.1 = Finset.univ) :
    Greedy g.priority Finset.univ g.attempts := by
  have h := ((valid_iff g).1 hv).2.2
  unfold Greedy
  rw [map_letter g hv]
  exact hu ▸ h

theorem all_labels (g : d.Word) (hv : g.Valid) (hu : g.1.1 = Finset.univ) (k : J) :
    k ∈ g.attempts.map Sigma.fst :=
  greedy_mem_labels (greedy_word g hv hu) k (Finset.mem_univ _)

theorem failure_mem (g : d.Word) (hv : g.Valid) {a : Attempt d.rules}
    (ha : a ∈ g.attempts) (hf : a.2.isSome = true) : a.1 ∈ g.1.failures := by
  rw [mem_failures, ← map_letter g hv]
  refine List.mem_map.2 ⟨a, ha, ?_⟩
  unfold letter
  rw [hf]

theorem separated_word (g : d.Word) (hv : g.Valid) (hu : g.1.1 = Finset.univ) :
    Separated (slotSet d.rules g.1) g.attempts := by
  refine ⟨slotSet_disjoint g.1, fun a ha hf => ?_, ?_⟩
  · exact exists_slot (failure_mem g hv ha hf)
  refine pairwise_of_countP_le (fun k => ∀ j, k ∉ slotSet d.rules g.1 j) fun k hk => ?_
  have h := run_count_eq (self_mem_neighbours (rules := d.rules)) k (greedy_word g hv hu) (by
    intro b hb hbf hmem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨j, hj⟩ := exists_slot (rules := d.rules) (failure_mem g hv ha hbf)
    exact hk j (hj hmem))
  rw [ite_eq_left (Finset.mem_univ k), List.countP_map] at h
  exact h.le

theorem attempts_restrict (g : d.Word) (A : Finset J) :
    (g.restrict A).attempts = g.attempts.filter fun a => decide (a.1 ∈ A) := by
  have h1 : (g.restrict A).attempts = (positions g.1 A).map g.attempt := by
    change List.ofFn (g.attempt ∘ (positions g.1 A).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have h2 : g.attempts = (List.finRange g.1.2.1.val).map g.attempt := by
    unfold Hist.Word.attempts
    rw [List.ofFn_eq_map]
  rw [h1, h2, List.filter_map]
  rfl

theorem map_letter_restrict (g : d.Word) (hv : g.Valid) (A : Finset J) :
    (g.restrict A).attempts.map letter = shapeWord (g.restrict A).1 := by
  have e : shapeWord (g.restrict A).1 = (shapeWord g.1).filter fun a => decide (a.1 ∈ A) :=
    shapeWord_restrict g.1 A
  rw [attempts_restrict, e, ← map_letter g hv, List.filter_map]
  rfl

/-- The local weight is the product of the Jacobians, densities and cutoffs. -/
theorem localWeight_eq (h : d.Word) (hm : h.attempts.map letter = shapeWord h.1)
    (r : State X Y n) :
    d.localWeight h r = jacL h.attempts r * bareL h.attempts r * cutL h.attempts r := by
  classical
  unfold StepData.localWeight cutL
  rw [jacobian_eq, nonlast_eq]
  congr 1
  refine Finset.prod_congr ?_ fun z _ => rfl
  unfold StepData.cutoffsFor
  refine Finset.filter_congr fun z _ => ?_
  unfold Hist.Word.moving
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_biUnion] at hx
    obtain ⟨hz, k, hk, hxk⟩ := hx
    rw [mem_failures, ← hm] at hk
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hk
    unfold letter at e
    rw [Prod.mk.injEq] at e
    exact ⟨a, ha, e.2, x, Finset.mem_inter.2 ⟨hz, e.1 ▸ hxk⟩⟩
  · rintro ⟨a, ha, hf, x, hx⟩
    rw [Finset.mem_inter] at hx
    refine ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_biUnion.2 ⟨a.1, ?_, hx.2⟩⟩⟩
    rw [mem_failures, ← hm]
    refine List.mem_map.2 ⟨a, ha, ?_⟩
    unfold letter
    rw [hf]

/-- The nonempty slots of the collection of a word are its restrictions. -/
theorem collection_cases (g : d.Word) (j : J) :
    (g.collection j = Sum.inl () ∧ slotSet d.rules g.1 j = ∅) ∨
      g.collection j = Sum.inr (g.restrict (slotSet d.rules g.1 j)) ∧
        (j ∈ g.1.failures ∧ ∀ k ∈ shapeComponent d.rules g.1 j, j ≤ k) := by
  classical
  have h := congrFun (collection_eq g) j
  by_cases hc : j ∈ g.1.failures ∧ ∀ k ∈ shapeComponent d.rules g.1 j, j ≤ k
  · refine Or.inr ⟨h.trans ?_, hc⟩
    unfold slot
    rw [ite_eq_right]
    · rfl
    intro he
    have h1 : slotSet d.rules g.1 j = ∅ := congrArg Prod.fst he
    have h2 : j ∈ slotSet d.rules g.1 j := by
      unfold slotSet
      rw [ite_eq_left hc]
      exact (mem_neighbourhood _ _).2
        ⟨j, self_mem_shapeComponent hc.1, self_mem_neighbours j⟩
    rw [h1] at h2
    exact Finset.notMem_empty _ h2
  · have h1 : slotSet d.rules g.1 j = ∅ := ite_eq_right hc
    refine Or.inl ⟨h.trans ?_, h1⟩
    have h2 : shapeRestrict g.1 (slotSet d.rules g.1 j) = emptyShape := by
      refine shape_ext h1 ?_
      rw [shapeWord_restrict, shapeWord_emptyShape, h1, List.filter_eq_nil_iff]
      simp
    unfold slot
    rw [ite_eq_left h2]

theorem prod_memberList (γ : d.Collection) (f : d.Word → ℝ) :
    ((memberList γ).map f).prod = ∏ j, Sum.elim (fun _ => 1) f (γ j) := by
  have h : ∀ l : List J, ((l.filterMap fun j => (γ j).getRight?).map f).prod =
      (l.map fun j => Sum.elim (fun _ => 1) f (γ j)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.filterMap_cons, List.map_cons, List.prod_cons, ← ih]
      cases γ j with
      | inl u => simp
      | inr g => simp
  unfold memberList
  rw [h, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  unfold members at hj
  rw [Finset.mem_filter, not_and] at hj
  have := hj (Finset.mem_univ j)
  cases hγ : γ j with
  | inl u => rfl
  | inr g => rw [hγ] at this; exact absurd rfl this

theorem mem_memberList (γ : d.Collection) (h : d.Word) :
    h ∈ memberList γ → ∃ j, γ j = Sum.inr h := by
  unfold memberList
  intro hh
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hh
  exact ⟨j, Sum.getRight?_eq_some_iff.1 hj⟩

section Properties

variable {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hP : RuleProperties d C P c₀ cPath)

include hP

theorem jacL_nonneg (w : List (Attempt d.rules)) (r : State X Y n) : 0 ≤ jacL w r := by
  refine suffixProd_nonneg _ (fun a v => ?_) w
  unfold jacOf
  split
  · exact zero_le_one
  · exact ((hP.jacobian _ _).2.2 _).1.le

theorem cutL_nonneg (w : List (Attempt d.rules)) (r : State X Y n) : 0 ≤ cutL w r :=
  Finset.prod_nonneg fun z _ => ((hP.cutoff z).2.2 _).1

theorem inWeight_nonneg (r : State X Y n) : 0 ≤ d.inWeight r := by
  unfold StepData.inWeight
  split
  · exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun z _ => ((hP.cutoff z).2.2 _).1)
  · exact le_rfl

/-- The collection of a full valid word with bounded failures is valid. -/
theorem collection_valid (g : d.Word) (hv : g.Valid)
    (hint : ∀ j h, g.collection j = Sum.inr h → h.Valid)
    (hb : CountBound C g.attempts) : Collection.Valid d.cap g.collection := by
  have hmov := fun j => (hP.moving j).1
  have hcap : (g.attempts.countP fun a => a.2.isSome) ≤ d.cap := by
    exact_mod_cast (failureCount_le hb hmov).trans hP.cap.1
  have key : ∀ j h, g.collection j = Sum.inr h → h = g.restrict (slotSet d.rules g.1 j) ∧
      j ∈ g.1.failures ∧ ∀ k ∈ shapeComponent d.rules g.1 j, j ≤ k := by
    intro j h hj
    rcases collection_cases g j with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1] at hj
      exact absurd hj (by simp)
    · rw [h1] at hj
      exact ⟨(Sum.inr.inj hj).symm, h2⟩
  refine ⟨fun j h hj => ?_, fun j k g' h' hjk hj hk => ?_⟩
  · have hval := hint j h hj
    obtain ⟨rfl, hf, hmin⟩ := key j h hj
    have hD : slotSet d.rules g.1 j =
        neighbourhood d.rules (shapeComponent d.rules g.1 j) := ite_eq_left ⟨hf, hmin⟩
    have hfail : (g.restrict (slotSet d.rules g.1 j)).1.failures =
        shapeComponent d.rules g.1 j := by
      change (shapeRestrict g.1 (slotSet d.rules g.1 j)).failures = _
      rw [hD]
      exact failures_restrict_component g.1 j
    refine ⟨⟨hval, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hfail]
      exact component_connected hf
    · rw [hfail]
      exact hD
    · refine le_trans ?_ hcap
      have e : shapeWord (g.restrict (slotSet d.rules g.1 j)).1 =
          (shapeWord g.1).filter fun a => decide (a.1 ∈ slotSet d.rules g.1 j) :=
        shapeWord_restrict g.1 _
      rw [count_eq_countP, e]
      refine (List.filter_sublist.countP_le).trans ?_
      rw [← map_letter g hv, List.countP_map]
      exact le_rfl
    · rw [hfail]
      exact self_mem_shapeComponent hf
    · rw [hfail]
      exact hmin
  · obtain ⟨rfl, _⟩ := key j g' hj
    obtain ⟨rfl, _⟩ := key k h' hk
    exact slotSet_disjoint (rules := d.rules) g.1 hjk

variable (g : d.Word) (hv : g.Valid) (hu : g.1.1 = Finset.univ)

include hv hu

/-- The member weights of the collection multiply to the factors of the full word. -/
theorem prod_member_weight (r : State X Y n) (hr : r ∈ d.output) :
    ((memberList g.collection).map fun h => d.localWeight h r).prod =
      jacL g.attempts r * bareL g.attempts r * ∏ z, d.cutoff z (undoL g.attempts r) := by
  have hsep := separated_word g hv hu
  have hslot : ∀ j, Sum.elim (fun _ => 1) (fun h => d.localWeight h r) (g.collection j) =
      jacL (g.attempts.filter fun a => decide (a.1 ∈ slotSet d.rules g.1 j)) r *
      bareL (g.attempts.filter fun a => decide (a.1 ∈ slotSet d.rules g.1 j)) r *
      cutL (g.attempts.filter fun a => decide (a.1 ∈ slotSet d.rules g.1 j)) r := by
    intro j
    rcases collection_cases g j with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have e : (g.attempts.filter fun a => decide (a.1 ∈ slotSet d.rules g.1 j)) = [] := by
        rw [h2, List.filter_eq_nil_iff]
        simp
      rw [h1, e]
      simp [jacL, bareL, cutL, suffixProd]
    · rw [h1, Sum.elim_inr, localWeight_eq _ (map_letter_restrict g hv _), attempts_restrict]
  rw [prod_memberList, Finset.prod_congr rfl fun j _ => hslot j, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← jacL_separated hP.locality hP.jacLocal hsep,
    ← bareL_separated hP.locality hsep,
    ← cutL_separated hP.locality hP.cutoffPatch hP.cutoffLocal hsep r
      (hP.outputCutoffs r hr)]

/-- A positive input weight and positive non-last densities bound the failures. -/
theorem countBound_of_pos (r : State X Y n) (hin : d.inWeight (undoL g.attempts r) ≠ 0)
    (hbare : bareL g.attempts r ≠ 0) : CountBound C g.attempts := by
  have hsupp : undoL g.attempts r ∈ d.inputSupport :=
    subset_closure (lt_of_le_of_ne (inWeight_nonneg hP _) (Ne.symm hin))
  have hw := supported_of_bare hP.normalized (greedy_retried (greedy_word g hv hu)) hbare
  exact (hP.runCount _ hsupp _ hw).2

variable (hint : ∀ j h, g.collection j = Sum.inr h → h.Valid)
  (hundo : ∀ r, Collection.undo g.collection (runState r g.attempts) = r)
  (hsupp : ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
    Collection.undo γ r ∈ d.inputSupport)

include hint hundo hsupp

theorem weight_identity (r : State X Y n) (hr : r ∈ d.output) :
    jacL g.attempts r * d.inWeight (undoL g.attempts r) * bareL g.attempts r =
      Real.exp (-d.b * d.energy r) * d.weight ∅ r g.collection := by
  classical
  have hu' : Collection.undo g.collection r = undoL g.attempts r := by
    have := hundo (undoL g.attempts r)
    rwa [runState_undoL] at this
  have hprod := prod_member_weight hP g hv hu r hr
  set Q := jacL g.attempts r * bareL g.attempts r *
    ∏ z, d.cutoff z (undoL g.attempts r) with hQ
  have hL : jacL g.attempts r * d.inWeight (undoL g.attempts r) * bareL g.attempts r =
      if undoL g.attempts r ∈ d.chart then
        Real.exp (-d.b * d.energy (undoL g.attempts r)) * Q else 0 := by
    unfold StepData.inWeight
    split
    · rw [hQ]
      ring
    · rw [mul_zero, zero_mul]
  have hR : Real.exp (-d.b * d.energy r) * d.weight ∅ r g.collection =
      if d.active ∅ r g.collection then
        Real.exp (-d.b * d.energy (undoL g.attempts r)) * Q else 0 := by
    unfold StepData.weight
    split
    · rw [hprod, ← mul_assoc, ← Real.exp_add]
      congr 2
      unfold StepData.exponent
      rw [hu']
      ring
    · rw [mul_zero]
  rw [hL, hR]
  by_cases h0 : Q = 0
  · simp [h0]
  have hiff : undoL g.attempts r ∈ d.chart ↔ d.active ∅ r g.collection := by
    constructor
    · intro hc
      have hbare : bareL g.attempts r ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hcut : ∏ z, d.cutoff z (undoL g.attempts r) ≠ 0 := right_ne_zero_of_mul h0
      have hin : d.inWeight (undoL g.attempts r) ≠ 0 := by
        unfold StepData.inWeight
        rw [ite_eq_left hc]
        exact mul_ne_zero (Real.exp_ne_zero _) hcut
      refine ⟨hP.domains.2.2.2.2.2 hr, collection_valid hP g hv hint
        (countBound_of_pos hP g hv hu r hin hbare), fun h hh => ⟨Set.notMem_empty _, ?_⟩⟩
      have hne : d.localWeight h r ≠ 0 := by
        intro hz
        refine h0 (hprod.symm.trans ?_)
        exact List.prod_eq_zero (List.mem_map.2 ⟨h, hh, hz⟩)
      refine lt_of_le_of_ne ?_ (Ne.symm hne)
      obtain ⟨j, hj⟩ := mem_memberList _ _ hh
      rcases collection_cases g j with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hj
        exact absurd hj (by simp)
      rw [h1] at hj
      obtain rfl := Sum.inr.inj hj
      rw [localWeight_eq _ (map_letter_restrict g hv _)]
      exact mul_nonneg (mul_nonneg (jacL_nonneg hP _ _) (bareL_nonneg hP.normalized _ _))
        (cutL_nonneg hP _ _)
    · intro ha
      have h := hsupp r hr _ ha
      rw [hu'] at h
      exact hP.domains.2.2.2.2.1 (hP.domains.2.2.2.1 h)
  exact if_congr hiff rfl rfl

/-- The sum over the forced indices of the densities of the reached ones. -/
theorem sum_forced (r : State X Y n) (L : Finset J) (K : ℕ)
    [∀ a : L → Fin K, Decidable (d.lastReached (forcedIndices a) g)] :
    (∑ a : L → Fin K, if d.lastReached (forcedIndices a) g then
        d.forwardDensity (forcedIndices a) (undoL g.attempts r) g else 0) =
      if ∀ j ∈ L, labelCount g.attempts j ≤ K then
        bareL g.attempts r * ∏ j ∈ Finset.univ \ L, (d.rules j).pass r else 0 := by
  have hret := greedy_retried (greedy_word g hv hu)
  have hall := all_labels g hv hu
  have hpos : ∀ j, 0 < labelCount g.attempts j := by
    intro j
    obtain ⟨a, ha, e⟩ := List.mem_map.1 (hall j)
    exact List.countP_pos_iff.2 ⟨a, ha, decide_eq_true e⟩
  have hiff := fun a : L → Fin K => lastReached_iff g hret hall L a
  have hterm : ∀ a : L → Fin K, (if d.lastReached (forcedIndices a) g then
        d.forwardDensity (forcedIndices a) (undoL g.attempts r) g else 0) =
      if ∀ j : L, (a j).val + 1 = labelCount g.attempts j.val then
        bareL g.attempts r * ∏ j ∈ Finset.univ \ L, (d.rules j).pass r else 0 := by
    intro a
    by_cases h : ∀ j : L, (a j).val + 1 = labelCount g.attempts j.val
    · rw [ite_eq_left h, ite_eq_left ((hiff a).2 h),
        forwardDensity_eq hP.locality g hret hall L a h r]
    · rw [ite_eq_right h, ite_eq_right (mt (hiff a).1 h)]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  by_cases hK : ∀ j ∈ L, labelCount g.attempts j ≤ K
  · rw [ite_eq_left hK]
    let a₀ : L → Fin K := fun j => ⟨labelCount g.attempts j.val - 1, by
      have h1 := hK j.val j.2
      have h2 := hpos j.val
      omega⟩
    have h0 : ∀ j : L, (a₀ j).val + 1 = labelCount g.attempts j.val := fun j => by
      have := hpos j.val
      change labelCount g.attempts j.val - 1 + 1 = _
      omega
    rw [Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ _), ite_eq_left h0]
    intro a _ ha
    refine ite_eq_right fun h => ha (funext fun j => Fin.ext ?_)
    have h1 := h j
    have h2 := h0 j
    omega
  · rw [ite_eq_right hK]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hK fun j hj => ?_
    have h1 := h ⟨j, hj⟩
    change (a ⟨j, hj⟩).val + 1 = labelCount g.attempts j at h1
    have := (a ⟨j, hj⟩).isLt
    omega

/-- The forced densities of one full valid word, summed over all indices. -/
theorem sum_forced_identity (r : State X Y n) (hr : r ∈ d.output) (L : Finset J) (K : ℕ)
    (hK : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K)
    [∀ a : L → Fin K, Decidable (d.lastReached (forcedIndices a) g)] :
    jacL g.attempts r * d.inWeight (undoL g.attempts r) *
      (∑ a : L → Fin K, if d.lastReached (forcedIndices a) g then
        d.forwardDensity (forcedIndices a) (undoL g.attempts r) g else 0) =
      Real.exp (-d.b * d.energy r) * d.weight ∅ r g.collection *
        ∏ j ∈ Finset.univ \ L, (d.rules j).pass r := by
  rw [sum_forced hP g hv hu hint hundo hsupp r L K,
    ← weight_identity hP g hv hu hint hundo hsupp r hr]
  split_ifs with h
  · ring
  by_cases h0 : d.inWeight (undoL g.attempts r) * bareL g.attempts r = 0
  · rw [mul_zero, mul_assoc (jacL g.attempts r), h0, mul_zero, zero_mul]
  refine absurd (fun j _ => ?_) h
  have hb := countBound_of_pos hP g hv hu r (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  exact labelCount_le (greedy_word g hv hu) (zero_le_one.trans hP.positive.1) hb
    (fun j => (hP.moving j).1) hK j

end Properties

end

end SigmaModel.HistoryForcedLast
