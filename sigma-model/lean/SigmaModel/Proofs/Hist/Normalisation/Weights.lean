module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Hist.Normalisation.Descent

/-!
# Measurability, bounds and energy sign of the history weights

For HistoryNormalisation (P2:L1789–1798, L1876–1878).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryNormalisation

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_symm (h : RuleProperties d C P c₀ cPath) (j : J) :
    Measurable fun r : (d.rules j).Mark × State X Y n => ((d.rules j).map r.1).symm r.2 :=
  (h.normalized j).2.2.2.2.2.1

theorem measurable_localWeight (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    Measurable fun p : d.Word × State X Y n => d.localWeight p.1 p.2 := by
  refine measurable_sigma_prod fun s => ?_
  have hpre : ∀ k, Measurable fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      d.preTest (⟨s, p.1⟩ : d.Word) p.2 k := by
    intro k
    simp only [StepData.preTest, preTest_eq_foldr]
    exact measurable_inverseFold (measurable_symm h) s _
  have hmark : ∀ i, Measurable fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      p.1.2 i := fun i =>
    (measurable_pi_apply (X := fun i => Unit ⊕ (d.rules (s.2.2 i).1).Mark) i).comp
      (measurable_snd.comp measurable_fst)
  simp only [StepData.localWeight]
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · let F : (i : Fin s.2.1.val) → (Unit ⊕ (d.rules (s.2.2 i).1).Mark) × State X Y n → ℝ :=
      fun i q => Sum.elim (fun _ => 1) (fun m => d.invJac (s.2.2 i).1 m q.2) q.1
    have hF : ∀ i, Measurable (F i) := fun i =>
      measurable_sum_prod measurable_const (hs.jacMeasurable _)
    have e : (fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
        d.jacobian (⟨s, p.1⟩ : d.Word) p.2) = fun p => ∏ i : Fin s.2.1.val,
          F i (p.1.2 i, d.preTest (⟨s, p.1⟩ : d.Word) p.2 (i.val + 1)) := by
      funext p
      unfold StepData.jacobian
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [Hist.Word.attempt, F]
      generalize p.1.2 i = x
      cases x <;> rfl
    rw [e]
    exact Finset.measurable_prod _ fun i _ => (hF i).comp ((hmark i).prodMk (hpre _))
  · classical
    change Measurable fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      ∏ i : Fin s.2.1.val, if d.last (⟨s, p.1⟩ : d.Word) i then 1
        else d.attemptDensity (⟨s, p.1⟩ : d.Word) p.2 i
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    refine Measurable.ite (MeasurableSet.const
      (∀ j : Fin s.2.1.val, i < j → (s.2.2 j).1 ≠ (s.2.2 i).1)) measurable_const ?_
    let F : (Unit ⊕ (d.rules (s.2.2 i).1).Mark) × State X Y n → ℝ :=
      fun q => Sum.elim (fun _ => (d.rules (s.2.2 i).1).pass q.2)
        (fun m => (d.rules (s.2.2 i).1).fail (q.2, m)) q.1
    have hF : Measurable F := measurable_sum_prod
      ((h.normalized _).2.2.1.comp measurable_snd)
      ((h.normalized _).2.2.2.1.comp (measurable_snd.prodMk measurable_fst))
    have e : (fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
        d.attemptDensity (⟨s, p.1⟩ : d.Word) p.2 i) =
        fun p => F (p.1.2 i, d.preTest (⟨s, p.1⟩ : d.Word) p.2 i.val) := by
      funext p
      unfold StepData.attemptDensity
      dsimp only [Hist.Word.attempt, F]
      generalize p.1.2 i = x
      cases x <;> rfl
    rw [e]
    exact hF.comp ((hmark i).prodMk (hpre _))
  · have hu : Measurable fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
        Hist.Word.undo (⟨s, p.1⟩ : d.Word) p.2 := by
      simp only [undo_eq_foldr]
      exact measurable_inverseFold (measurable_symm h) s _
    change Measurable fun p : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      ∏ z ∈ Finset.univ.filter (fun z => (d.cutoffPatch z ∩
        s.failures.biUnion fun j => (d.rules j).moving).Nonempty),
        d.cutoff z (Hist.Word.undo (⟨s, p.1⟩ : d.Word) p.2)
    exact Finset.measurable_prod _ fun z _ => (h.cutoff z).1.comp hu

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_bounds (h : RuleProperties d C P c₀ cPath) (g : d.Word)
    (r : State X Y n) :
    0 ≤ d.localWeight g r ∧ d.localWeight g r ≤ C ^ d.budget * C ^ d.budget := by
  have hC : 1 ≤ C := h.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hm : C ^ g.1.2.1.val ≤ C ^ d.budget :=
    pow_le_pow_right₀ hC (Nat.le_of_lt_succ g.1.2.1.isLt)
  have hprod : ∀ f : Fin g.1.2.1.val → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ C) →
      0 ≤ ∏ i, f i ∧ ∏ i, f i ≤ C ^ d.budget := by
    intro f hf
    refine ⟨Finset.prod_nonneg fun i _ => (hf i).1, le_trans ?_ hm⟩
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (hf i).1) fun i _ => (hf i).2
    simpa using this
  have hj : 0 ≤ d.jacobian g r ∧ d.jacobian g r ≤ C ^ d.budget := by
    refine hprod _ fun i => ?_
    split
    · exact ⟨zero_le_one, hC⟩
    · exact ⟨((h.jacobian _ _).2.2 _).1.le, ((h.jacobian _ _).2.2 _).2⟩
  have hd : ∀ i, 0 ≤ d.attemptDensity g r i ∧ d.attemptDensity g r i ≤ C := by
    intro i
    unfold StepData.attemptDensity
    split
    · have := (h.normalized (g.attempt i).1).2.2.2.2.2.2.2.1
        (d.preTest g r i.val)
      exact ⟨this.1, this.2.trans hC⟩
    · exact ⟨(h.normalized _).2.2.2.2.2.2.2.2.1 _, h.failBound _ _ _⟩
  have hc : 0 ≤ ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) ∧
      ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) ≤ 1 :=
    ⟨Finset.prod_nonneg fun z _ => ((h.cutoff z).2.2 _).1,
      Finset.prod_le_one₀ (fun z _ => ((h.cutoff z).2.2 _).1) fun z _ => ((h.cutoff z).2.2 _).2⟩
  unfold StepData.localWeight
  classical
  have hD : 0 ≤ (∏ i, if d.last g i then 1 else d.attemptDensity g r i) ∧
      (∏ i, if d.last g i then 1 else d.attemptDensity g r i) ≤ C ^ d.budget := by
    refine hprod _ fun i => ?_
    split
    · exact ⟨zero_le_one, hC⟩
    · exact hd i
  refine ⟨mul_nonneg (mul_nonneg hj.1 hD.1) hc.1, ?_⟩
  have h2 := mul_le_mul hj.2 hD.2 hD.1 (pow_nonneg hC0 _)
  simpa using mul_le_mul h2 hc.2 hc.1 (mul_nonneg (pow_nonneg hC0 _) (pow_nonneg hC0 _))

omit [DecidableEq X] [DecidableEq Y] in
theorem backed_of_pos (h : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.Valid)
    (r : State X Y n) (hpos : 0 < d.localWeight g r) : Backed g.attempts r := by
  classical
  intro a t hat m hm
  have hlen : g.attempts.length = g.1.2.1.val := List.length_ofFn
  have hsuf := List.suffix_iff_eq_drop.1 hat
  have htl := hat.length_le
  rw [List.length_cons] at hsuf htl
  set k := g.attempts.length - (t.length + 1) with hk
  have hk' : k < g.1.2.1.val := by omega
  have ha : a = g.attempt ⟨k, hk'⟩ := by
    rw [List.drop_eq_getElem_cons (by omega : k < g.attempts.length)] at hsuf
    exact (List.cons.inj hsuf).1.trans (List.getElem_ofFn _)
  have hfail : (g.attempt ⟨k, hk'⟩).2.isSome := by
    rw [← ha, hm]
    rfl
  have hne : ¬d.last g ⟨k, hk'⟩ := by
    obtain ⟨j, hj, he⟩ := exists_later g hg _ hfail
    exact fun hl => hl j hj he
  have hprod : (∏ i, if d.last g i then 1 else d.attemptDensity g r i) ≠ 0 := by
    intro h0
    unfold StepData.localWeight at hpos
    rw [h0, mul_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hne0 := Finset.prod_ne_zero_iff.1 hprod ⟨k, hk'⟩ (Finset.mem_univ _)
  rw [ite_eq_right hne] at hne0
  have hu : unwind (a :: t) r = d.preTest g r k := by
    rw [hsuf, StepData.preTest, List.foldl_reverse]
    rfl
  have key : ∀ b : Attempt d.rules, b = g.attempt ⟨k, hk'⟩ →
      ∀ m : (d.rules b.1).Mark, b.2 = some m →
      d.attemptDensity g r ⟨k, hk'⟩ = (d.rules b.1).fail (d.preTest g r k, m) := by
    rintro b rfl m hm
    unfold StepData.attemptDensity
    rw [hm]
  rw [hu]
  refine lt_of_le_of_ne ((h.normalized _).2.2.2.2.2.2.2.2.1 _) ?_
  rw [← key a ha m hm]
  exact hne0.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList {budget : ℕ} {rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n}
    {γ : Collection rules budget} {g : Hist.Word rules (budget := budget)} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  simp only [memberList, List.mem_filterMap, Finset.mem_sort, members, Finset.mem_filter,
    Finset.mem_univ, true_and, Sum.getRight?_eq_some_iff]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by rw [h]; rfl, h⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem energy_le_undo (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.chart) {γ : d.Collection} (hv : Collection.Valid d.cap γ)
    (hpos : ∀ g ∈ memberList γ, 0 < d.localWeight g r) :
    d.energy r ≤ d.energy (Collection.undo γ r) := by
  have hd : ∀ j, (d.rules j).Descends d.energy d.chart c₀ := fun j z mark hs hD =>
    h.descent j mark z hs hD
  refine collection_descent (block := d.block) (obsBlock := d.obsBlock) (rules := d.rules)
    h.locality h.blockMap h.positive.2.2.1.le hd (r := r) (memberList γ) ?_ (fun g hg => ?_) r hr
    fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · refine List.Pairwise.filterMap _ (fun j k hjk g hg g' hg' => ?_) (Finset.sort_nodup _ _)
    exact hv.2 j k g g' hjk (Sum.getRight?_eq_some_iff.1 hg) (Sum.getRight?_eq_some_iff.1 hg')
  · obtain ⟨j, hj⟩ := mem_memberList.1 hg
    have hh := (hv.1 j g hj).1
    exact ⟨hh.1, hh.2.2.1, backed_of_pos h g hh.1 r (hpos g hg)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem prod_memberList {budget : ℕ} {rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n}
    (γ : Collection rules budget) (w : Hist.Word rules (budget := budget) → ℝ) :
    ((memberList γ).map w).prod = ∏ j, Sum.elim (fun _ => 1) w (γ j) := by
  have h : ∀ l : List J, ((l.filterMap fun j => (γ j).getRight?).map w).prod =
      (l.map fun j => Sum.elim (fun _ => 1) w (γ j)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.filterMap_cons, List.map_cons, List.prod_cons]
      cases hj : γ j with
      | inl u => simpa using ih
      | inr g => simp [ih]
  rw [memberList, h, ((Finset.sort_perm_toList _ _).map _).prod_eq, Finset.prod_map_toList]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  cases hγ : γ j with
  | inl u => rfl
  | inr g => exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hγ]; rfl⟩) hj

theorem measurableSet_active (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} (hE : MeasurableSet E) :
    MeasurableSet {p : State X Y n × d.Collection | d.active E p.1 p.2} := by
  have hslot : MeasurableSet {q : (Unit ⊕ d.Word) × State X Y n |
      ∀ g, q.1 = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g q.2} := by
    refine measurableSet_setOfPred.2 (measurable_sum_prod ?_ ?_)
    · have e : (fun p : Unit × State X Y n => ∀ g : d.Word,
          (Sum.inl p.1 : Unit ⊕ d.Word) = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g p.2) =
          fun _ => True := by
        funext p
        simp
      rw [e]
      exact measurable_const
    · have e : (fun p : d.Word × State X Y n => ∀ g : d.Word,
          (Sum.inr p.1 : Unit ⊕ d.Word) = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g p.2) =
          fun p => p.1 ∉ E ∧ 0 < d.localWeight p.1 p.2 := by
        funext p
        simp
      rw [e]
      exact measurableSet_setOfPred.1 (((hE.preimage measurable_fst).compl).inter
        (measurableSet_lt measurable_const (measurable_localWeight h hs)))
  have h1 : MeasurableSet {p : State X Y n × d.Collection | p.1 ∈ d.chart} :=
    h.domains.1.measurableSet.preimage measurable_fst
  have h2 : MeasurableSet {p : State X Y n × d.Collection | Collection.Valid d.cap p.2} :=
    (measurableSet_collectionValid d.cap).preimage measurable_snd
  have h3 : MeasurableSet (⋂ j, {p : State X Y n × d.Collection |
      ∀ g, p.2 j = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g p.1}) := by
    refine MeasurableSet.iInter fun j => hslot.preimage
      (f := fun p : State X Y n × d.Collection => (p.2 j, p.1)) ?_
    exact ((measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) j).comp
      measurable_snd).prodMk measurable_fst
  have e : {p : State X Y n × d.Collection | d.active E p.1 p.2} =
      {p | p.1 ∈ d.chart} ∩ ({p | Collection.Valid d.cap p.2} ∩ ⋂ j, {p |
        ∀ g, p.2 j = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g p.1}) := by
    ext p
    simp only [StepData.active, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      mem_memberList]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun H j g hg => H g ⟨j, hg⟩, fun H g ⟨j, hg⟩ => H j g hg⟩
  rw [e]
  exact h1.inter (h2.inter h3)

theorem measurable_weight (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} (hE : MeasurableSet E) :
    Measurable fun p : State X Y n × d.Collection => d.weight E p.1 p.2 := by
  classical
  simp only [StepData.weight]
  refine Measurable.ite (measurableSet_active h hs hE) (Measurable.mul ?_ ?_) measurable_const
  · exact (measurable_const.mul ((h.energy.1.comp
      (measurable_collectionUndo (measurable_symm h))).sub
      (h.energy.1.comp measurable_fst))).exp
  · simp only [prod_memberList]
    refine Finset.measurable_prod _ fun j _ => ?_
    let F : (Unit ⊕ d.Word) × State X Y n → ℝ :=
      fun q => Sum.elim (fun _ => 1) (fun g => d.localWeight g q.2) q.1
    have hF : Measurable F :=
      measurable_sum_prod measurable_const (measurable_localWeight h hs)
    have hg : Measurable fun p : State X Y n × d.Collection => (p.2 j, p.1) :=
      ((measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) j).comp
        measurable_snd).prodMk measurable_fst
    change Measurable fun p : State X Y n × d.Collection => F (p.2 j, p.1)
    exact hF.comp hg

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem weight_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) :
    0 ≤ d.weight E r γ := by
  classical
  unfold StepData.weight
  split_ifs with ha
  · refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun x hx => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    exact (ha.2.2 g hg).2.le
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem weight_le (h : RuleProperties d C P c₀ cPath) (E : Set d.Word) (r : State X Y n)
    (γ : d.Collection) :
    d.weight E r γ ≤ (C ^ d.budget * C ^ d.budget) ^ Fintype.card J := by
  classical
  have hC : 1 ≤ C := h.positive.1
  have hK : 1 ≤ C ^ d.budget * C ^ d.budget :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hC)
  unfold StepData.weight
  split_ifs with ha
  · have he : Real.exp (d.exponent r γ) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have hd := energy_le_undo h ha.1 ha.2.1 fun g hg => (ha.2.2 g hg).2
      have hb : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
      unfold StepData.exponent
      nlinarith
    have hf : ∀ j : J, 0 ≤ Sum.elim (fun _ => (1 : ℝ)) (fun g => d.localWeight g r) (γ j) ∧
        Sum.elim (fun _ => (1 : ℝ)) (fun g => d.localWeight g r) (γ j) ≤
          C ^ d.budget * C ^ d.budget := by
      intro j
      cases γ j with
      | inl u => exact ⟨zero_le_one, hK⟩
      | inr g => exact localWeight_bounds h g r
    rw [prod_memberList]
    have hp : ∏ j, Sum.elim (fun _ => (1 : ℝ)) (fun g => d.localWeight g r) (γ j) ≤
        (C ^ d.budget * C ^ d.budget) ^ Fintype.card J := by
      have := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (hf j).1) fun j _ => (hf j).2
      simpa using this
    have := mul_le_mul he hp (Finset.prod_nonneg fun j _ => (hf j).1) zero_le_one
    simpa using this
  · exact pow_nonneg (zero_le_one.trans hK) _

omit [DecidableEq X] [DecidableEq Y] in
theorem isFiniteMeasure_historyReference (h : RuleProperties d C P c₀ cPath) (cap : ℕ) :
    IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) cap) := by
  have hmark : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    have := (h.normalized (s.2.2 i).1).1
    unfold markReference
    split_ifs <;> infer_instance
  have hpri : IsFiniteMeasure priorityReference := by
    refine ⟨?_⟩
    simp [priorityReference]
  have hw : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    refine ⟨?_⟩
    rw [wordReference, Measure.sum_fintype, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun s _ => measure_lt_top _ _
  unfold historyReference
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem reference_facts (h : RuleProperties d C P c₀ cPath) :
    IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap) ∧
      collectionReference (rules := d.rules) (budget := d.budget) d.cap {empty} = 1 := by
  have := isFiniteMeasure_historyReference h d.cap
  refine ⟨by unfold collectionReference; infer_instance, ?_⟩
  have e : ({empty} : Set d.Collection) =
      Set.univ.pi fun _ => Set.range (Sum.inl : Unit → Unit ⊕ d.Word) := by
    ext γ
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_range, funext_iff, empty]
    exact forall_congr' fun j => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  have hm : MeasurableSet ({empty} : Set d.Collection) := by
    rw [e]
    exact MeasurableSet.univ_pi fun _ => measurableSet_range_inl
  have hv : ({empty} : Set d.Collection) ∩ {γ | Collection.Valid d.cap γ} = {empty} := by
    refine Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ⟨fun j g hg => ?_,
      fun j k g g' _ hg => ?_⟩)
    · exact (Sum.inl_ne_inr hg).elim
    · exact (Sum.inl_ne_inr hg).elim
  unfold collectionReference
  rw [Measure.restrict_apply hm, hv, e, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ => ?_
  have hp : Sum.inr ⁻¹' Set.range (Sum.inl : Unit → Unit ⊕ d.Word) = ∅ := by
    ext g
    simp
  rw [Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_range_self _),
    Measure.map_apply measurable_inr measurableSet_range_inl, hp, measure_empty, add_zero]

end SigmaModel.HistoryNormalisation
