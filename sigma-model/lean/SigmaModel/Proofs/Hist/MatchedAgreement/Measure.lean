module

public import SigmaModel.Proofs.Hist.MatchedAgreement.Words
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Measurable sets of words and collections (P2:L1781–1785, L2176)

The histories, the retained words and the retained collections are measurable. Priorities are
tie free for almost every word of the reference measure.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedAgreement

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurableSet_word {S : Set (Hist.Word rules (budget := budget))}
    (h : ∀ s : Shape J budget, MeasurableSet (Sigma.mk s ⁻¹' S)) : MeasurableSet S :=
  MeasurableSpace.measurableSet_iInf.mpr h

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurable_mk (s : Shape J budget) :
    Measurable (Sigma.mk (β := fun s : Shape J budget => (s.1 → ℝ) × Marks rules s) s) :=
  fun _ hS => MeasurableSpace.measurableSet_iInf.mp hS s

omit [Fintype B] in
/-- The pending sets of a word whose success pattern is `q`. -/
noncomputable def pendingOf (s : Shape J budget) (q : Fin s.2.1.val → Bool)
    (rules : J → MoveRule X Y B block obsBlock n) (k : ℕ) : Finset J :=
  ((List.ofFn fun i => ((s.2.2 i).1, q i)).take k).foldl (fun A a =>
    if a.2 then A ∪ (neighbours rules a.1 ∩ s.1) else A.erase a.1) s.1

private theorem isSome_getRight {α β : Type*} (x : α ⊕ β) : x.getRight?.isSome = x.isRight := by
  cases x <;> rfl

omit [Fintype B] in
theorem pending_eq (s : Shape J budget) (p : s.1 → ℝ) (μ : Marks rules s) (k : ℕ) :
    Hist.Word.pending (⟨s, p, μ⟩ : Hist.Word rules (budget := budget)) k =
      pendingOf s (fun i => (μ i).isRight) rules k := by
  have h : (List.ofFn fun i => ((s.2.2 i).1, (μ i).isRight)) =
      (Hist.Word.attempts (⟨s, p, μ⟩ : Hist.Word rules (budget := budget))).map
        fun a => (a.1, a.2.isSome) := by
    unfold Hist.Word.attempts
    rw [List.map_ofFn]
    congr 1
    funext i
    change ((s.2.2 i).1, (μ i).isRight) = ((s.2.2 i).1, (μ i).getRight?.isSome)
    rw [isSome_getRight]
  unfold pendingOf Hist.Word.pending
  rw [h, ← List.map_take, List.foldl_map]
  congr 1
  funext A a
  obtain ⟨j, o⟩ := a
  cases o <;> rfl

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurable_priority (s : Shape J budget) (j : J) [DecidableEq J] :
    Measurable fun p : s.1 → ℝ => if h : j ∈ s.1 then p ⟨j, h⟩ else 0 := by
  by_cases h : j ∈ s.1
  · simp only [h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]
    exact measurable_const

omit [Fintype B] in
theorem measurableSet_valid :
    MeasurableSet {g : Hist.Word rules (budget := budget) | g.Valid} := by
  refine measurableSet_word fun s => ?_
  let pr : (s.1 → ℝ) → J → ℝ := fun p j => if h : j ∈ s.1 then p ⟨j, h⟩ else 0
  let q : Fin s.2.1.val → Bool := fun i => (s.2.2 i).2
  let P := pendingOf s q rules
  have he : Sigma.mk s ⁻¹' {g : Hist.Word rules (budget := budget) | g.Valid} =
      {z : (s.1 → ℝ) × Marks rules s |
        (∀ i, (z.2 i).isRight = q i) ∧ (∀ j ∈ s.1, 0 ≤ pr z.1 j ∧ pr z.1 j ≤ 1) ∧
        (∀ i : Fin s.2.1.val, (s.2.2 i).1 ∈ P i.val ∧ ∀ k ∈ P i.val,
          pr z.1 (s.2.2 i).1 < pr z.1 k ∨
            (pr z.1 (s.2.2 i).1 = pr z.1 k ∧ (s.2.2 i).1 ≤ k)) ∧
        P s.2.1.val = ∅} := by
    ext ⟨p, μ⟩
    have hsome : ∀ i : Fin s.2.1.val, (μ i).getRight?.isSome = (μ i).isRight :=
      fun i => isSome_getRight _
    constructor
    · intro h
      have hq : ∀ i, (μ i).isRight = q i := fun i =>
        (hsome i).symm.trans (h.2.1 i).2.1
      have hP : ∀ k, Hist.Word.pending (⟨s, p, μ⟩ : Hist.Word rules (budget := budget)) k =
          P k := fun k => by
        rw [pending_eq, funext hq]
      refine ⟨hq, h.1, fun i => ?_, (hP _).symm.trans h.2.2⟩
      rw [← hP]
      exact ⟨(h.2.1 i).1, (h.2.1 i).2.2⟩
    · rintro ⟨hq, h1, h2, h3⟩
      have hP : ∀ k, Hist.Word.pending (⟨s, p, μ⟩ : Hist.Word rules (budget := budget)) k =
          P k := fun k => by
        rw [pending_eq, funext hq]
      refine ⟨h1, fun i => ?_, (hP _).trans h3⟩
      have h4 := h2 i
      rw [← hP] at h4
      exact ⟨h4.1, (hsome i).trans (hq i), h4.2⟩
  rw [he]
  have hpr : ∀ j, Measurable fun z : (s.1 → ℝ) × Marks rules s => pr z.1 j :=
    fun j => (measurable_priority s j).comp measurable_fst
  have hright : ∀ i : Fin s.2.1.val,
      Measurable fun z : (s.1 → ℝ) × Marks rules s => (z.2 i).isRight := by
    intro i
    have h : Measurable (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) :=
      measurable_fun_sum measurable_const measurable_const
    exact h.comp ((measurable_pi_apply i).comp measurable_snd)
  have h1 : MeasurableSet {z : (s.1 → ℝ) × Marks rules s | ∀ i, (z.2 i).isRight = q i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hright i (measurableSet_singleton (q i))
  have h2 : MeasurableSet
      {z : (s.1 → ℝ) × Marks rules s | ∀ j ∈ s.1, 0 ≤ pr z.1 j ∧ pr z.1 j ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const (hpr j)).inter
        (measurableSet_le (hpr j) measurable_const)
  have h3 : MeasurableSet {z : (s.1 → ℝ) × Marks rules s | ∀ i : Fin s.2.1.val,
      (s.2.2 i).1 ∈ P i.val ∧ ∀ k ∈ P i.val, pr z.1 (s.2.2 i).1 < pr z.1 k ∨
        (pr z.1 (s.2.2 i).1 = pr z.1 k ∧ (s.2.2 i).1 ≤ k)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    refine (MeasurableSet.const _).inter ?_
    change MeasurableSet {z : (s.1 → ℝ) × Marks rules s | ∀ k ∈ P i.val,
      pr z.1 (s.2.2 i).1 < pr z.1 k ∨ (pr z.1 (s.2.2 i).1 = pr z.1 k ∧ (s.2.2 i).1 ≤ k)}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_lt (hpr _) (hpr k)).union
      ((measurableSet_eq_fun (hpr _) (hpr k)).inter (MeasurableSet.const _))
  exact h1.inter (h2.inter (h3.inter (MeasurableSet.const _)))

omit [Fintype B] [Fintype J] [LinearOrder J] in
/-- A property of the shape of a word is measurable. -/
theorem measurableSet_shape (P : Shape J budget → Prop) :
    MeasurableSet {g : Hist.Word rules (budget := budget) | P g.1} :=
  measurableSet_word fun s => MeasurableSet.const (P s)

omit [Fintype B] in
theorem measurableSet_isHistory (cap : ℕ) :
    MeasurableSet {g : Hist.Word rules (budget := budget) | g.IsHistory cap} :=
  measurableSet_valid.inter (measurableSet_shape fun s =>
    connected rules s.failures ∧ s.1 = neighbourhood rules s.failures ∧ s.count ≤ cap)

omit [Fintype B] [Fintype J] in
theorem measurableSet_tieFree [Countable J] :
    MeasurableSet {g : Hist.Word rules (budget := budget) |
      ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} := by
  classical
  refine measurableSet_word fun s => ?_
  change MeasurableSet {z : (s.1 → ℝ) × Marks rules s | ∀ j ∈ s.1, ∀ k ∈ s.1, j ≠ k →
    (if h : j ∈ s.1 then z.1 ⟨j, h⟩ else 0) ≠ (if h : k ∈ s.1 then z.1 ⟨k, h⟩ else 0)}
  have hpr : ∀ j, Measurable fun z : (s.1 → ℝ) × Marks rules s =>
      if h : j ∈ s.1 then z.1 ⟨j, h⟩ else 0 :=
    fun j => (measurable_priority s j).comp measurable_fst
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_eq_fun (hpr j) (hpr k)).compl

omit [Fintype B] in
/-- Valid collections whose members all lie in a measurable family of words. -/
theorem measurableSet_collections (cap : ℕ)
    {H : Set (Hist.Word rules (budget := budget))} (hH : MeasurableSet H) :
    MeasurableSet {γ : Collection rules budget |
      Collection.Valid cap γ ∧ ∀ g ∈ memberList γ, g ∈ H} := by
  classical
  let labels : Unit ⊕ Hist.Word rules (budget := budget) → Finset J :=
    Sum.elim (fun _ => ∅) fun g => g.1.1
  let : MeasurableSpace (Finset J) := ⊤
  have hlabels : Measurable labels := by
    refine measurable_fun_sum measurable_const (measurable_to_countable' fun T => ?_)
    exact measurableSet_shape fun s : Shape J budget => s.1 = T
  let G : J → Set (Hist.Word rules (budget := budget)) := fun j =>
    {g | g.IsHistory cap ∧ j ∈ g.1.failures ∧ (∀ k ∈ g.1.failures, j ≤ k) ∧ g ∈ H}
  have hG : ∀ j, MeasurableSet (G j) := fun j =>
    (measurableSet_isHistory cap).inter (((measurableSet_shape fun s : Shape J budget =>
      j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k).inter hH).congr (by
        ext g; exact and_assoc))
  have he : {γ : Collection rules budget |
      Collection.Valid cap γ ∧ ∀ g ∈ memberList γ, g ∈ H} =
      (⋂ j, {γ : Collection rules budget | ∀ g, γ j = Sum.inr g → g ∈ G j}) ∩
      ⋂ j, ⋂ k, ⋂ _ : j ≠ k,
        {γ : Collection rules budget | Disjoint (labels (γ j)) (labels (γ k))} := by
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hm⟩
      refine ⟨fun j g hj => ?_, fun j k hjk => ?_⟩
      · have h1 := hv.1 j g hj
        exact ⟨h1.1, h1.2.1, h1.2.2, hm g ((mem_memberList γ g).mpr ⟨j, hj⟩)⟩
      · match hj : γ j, hk : γ k with
        | Sum.inl _, _ => exact Finset.disjoint_empty_left _
        | Sum.inr _, Sum.inl _ => exact Finset.disjoint_empty_right _
        | Sum.inr g, Sum.inr h => exact hv.2 j k g h hjk hj hk
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun j g hj => ?_, fun j k g h hjk hj hk => ?_⟩, fun g hg => ?_⟩
      · have h3 := h1 j g hj
        exact ⟨h3.1, h3.2.1, h3.2.2.1⟩
      · have h3 := h2 j k hjk
        rw [hj, hk] at h3
        exact h3
      · obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
        exact (h1 j g hj).2.2.2
  rw [he]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
  · have h : MeasurableSet {x : Unit ⊕ Hist.Word rules (budget := budget) |
        ∀ g, x = Sum.inr g → g ∈ G j} := by
      refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
      · convert MeasurableSet.univ
        ext u
        simp
      · convert hG j
        ext g
        simp
    exact measurable_pi_apply (X := fun _ : J => Unit ⊕ Hist.Word rules (budget := budget))
      j h
  · have h : Measurable fun γ : Collection rules budget => (labels (γ j), labels (γ k)) :=
      (hlabels.comp (measurable_pi_apply j)).prodMk (hlabels.comp (measurable_pi_apply k))
    exact h (MeasurableSet.of_discrete (s := {p : Finset J × Finset J | Disjoint p.1 p.2}))

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem finite_markReference (hfin : ∀ j, IsFiniteMeasure (rules j).reference)
    (s : Shape J budget) (i : Fin s.2.1.val) :
    IsFiniteMeasure (markReference (rules := rules) s i) := by
  unfold markReference
  split
  · have := hfin (s.2.2 i).1
    infer_instance
  · infer_instance

theorem finite_priorityReference : IsFiniteMeasure priorityReference :=
  isFiniteMeasure_restrict.mpr (by simp)

omit [Fintype B] [LinearOrder J] in
theorem finite_wordReference [DecidableEq J] (hfin : ∀ j, IsFiniteMeasure (rules j).reference) :
    IsFiniteMeasure (wordReference (rules := rules) (budget := budget)) := by
  have := finite_markReference (budget := budget) (rules := rules) hfin
  have := finite_priorityReference
  unfold wordReference
  rw [Measure.sum_fintype]
  infer_instance

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem priority_tie_null {ι : Type} [Fintype ι] {a b : ι} (hab : a ≠ b) :
    Measure.pi (fun _ : ι => priorityReference) {p : ι → ℝ | p a = p b} = 0 := by
  classical
  have := finite_priorityReference
  have hle : Measure.pi (fun _ : ι => priorityReference) ≤ (volume : Measure (ι → ℝ)) := by
    unfold priorityReference
    rw [← Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ))]
    exact Measure.restrict_le_self
  refine le_antisymm ((hle _).trans (le_of_eq ?_)) zero_le
  let S : Submodule ℝ (ι → ℝ) := LinearMap.ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a - LinearMap.proj b)
  have hS : {p : ι → ℝ | p a = p b} = (S : Set (ι → ℝ)) := by
    ext p
    simp [S, sub_eq_zero]
  rw [hS]
  refine Measure.addHaar_submodule _ S fun h => ?_
  have : Pi.single a (1 : ℝ) ∈ S := h ▸ Submodule.mem_top
  simp [S, hab.symm] at this

omit [Fintype B] in
theorem tie_null [DecidableEq J] (hfin : ∀ j, IsFiniteMeasure (rules j).reference) :
    wordReference (rules := rules) (budget := budget)
      {g | ¬∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} = 0 := by
  have := finite_markReference (budget := budget) (rules := rules) hfin
  have hm : MeasurableSet {g : Hist.Word rules (budget := budget) |
      ¬∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} :=
    measurableSet_tieFree.compl
  unfold wordReference
  rw [Measure.sum_apply _ hm]
  have := finite_priorityReference
  refine ENNReal.tsum_eq_zero.mpr fun s => ?_
  rw [Measure.map_apply (measurable_mk s) hm]
  have hsub : Sigma.mk s ⁻¹' {g : Hist.Word rules (budget := budget) |
      ¬∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} ⊆
      ⋃ a : s.1, ⋃ b : s.1, ⋃ _ : a ≠ b, {p : s.1 → ℝ | p a = p b} ×ˢ Set.univ := by
    rintro ⟨p, μ⟩ h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨j, hj, k, hk, hjk, he⟩ := h
    simp only [Set.mem_iUnion]
    refine ⟨⟨j, hj⟩, ⟨k, hk⟩, fun h => hjk (Subtype.ext_iff.mp h), ?_, trivial⟩
    simpa only [Set.mem_ofPred_eq, Hist.Word.priority, hj, hk, ↓reduceDIte] using he
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun a => measure_iUnion_null fun b =>
    measure_iUnion_null fun hab => ?_
  rw [Measure.prod_prod, priority_tie_null hab, zero_mul]

omit [Fintype B] in
/-- Almost every collection of the reference measure has tie free members. -/
theorem ae_tieFree (hfin : ∀ j, IsFiniteMeasure (rules j).reference) (cap : ℕ) :
    ∀ᵐ γ ∂(collectionReference (rules := rules) (budget := budget) cap),
      ∀ g ∈ memberList γ, ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k →
        g.priority j ≠ g.priority k := by
  have := finite_wordReference (budget := budget) (rules := rules) hfin
  have : IsFiniteMeasure (historyReference (rules := rules) (budget := budget) cap) := by
    unfold historyReference
    infer_instance
  have hcoord : ∀ j : J, ∀ᵐ γ ∂(Measure.pi fun j : J => Measure.dirac (Sum.inl ()) +
      ((historyReference (rules := rules) (budget := budget) cap).restrict
        {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr),
      ∀ g, γ j = Sum.inr g →
        ∀ a ∈ g.1.1, ∀ b ∈ g.1.1, a ≠ b → g.priority a ≠ g.priority b := by
    intro j
    rw [ae_iff]
    let N : Set (Unit ⊕ Hist.Word rules (budget := budget)) := Sum.inr ''
      {g | ¬∀ a ∈ g.1.1, ∀ b ∈ g.1.1, a ≠ b → g.priority a ≠ g.priority b}
    have hN : MeasurableSet N :=
      measurableSet_inr_image.mpr measurableSet_tieFree.compl
    refine measure_mono_null (t := Function.eval j ⁻¹' N) (fun γ h => ?_)
      (Measure.pi_eval_preimage_null _ ?_)
    · simp only [Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨g, hg, h⟩ := h
      exact ⟨g, by simpa only [Set.mem_ofPred_eq, not_forall] using h, hg.symm⟩
    · rw [Measure.add_apply, Measure.dirac_apply' _ hN,
        Set.indicator_of_notMem (by rintro ⟨g, -, h⟩; exact Sum.inr_ne_inl h), zero_add,
        Measure.map_apply measurable_inr hN,
        Set.preimage_image_eq _ Sum.inr_injective]
      refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
      unfold historyReference
      exact (Measure.restrict_apply_le _ _).trans (tie_null hfin).le
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_all_iff.mpr hcoord] with γ h g hg
  obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
  exact h j g hj

end SigmaModel.HistoryMatchedAgreement
