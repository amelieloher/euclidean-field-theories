module

public import SigmaModel.Proofs.Hist.ForcedLast.Change
public import SigmaModel.Proofs.Hist.ForcedLast.Identity
public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Hist.Law
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# `HistoryForcedLast.Stmt` from the statements it uses (P2:L1883–1890, L1787–1800,
L1839–1864)

The sum over the imposed indices of the laws of full runs, read at the final state
and collection, is the omitted density. The proof changes variables from the
initial to the final state of every full word and then pushes the words to their
collections, so it also covers zeros of the pass probabilities.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryForcedLast

noncomputable section

set_option linter.unusedSectionVars false

/-! ### General measurability on sigma types -/

theorem measurableEmbedding_sigma_mk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Σ i, β i) := by
  refine ⟨sigma_mk_injective, measurable_sigma_mk i, fun {s} hs => measurableSet_sigma fun j => ?_⟩
  by_cases h : i = j
  · subst h
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · rw [Set.preimage_image_sigmaMk_of_ne (Ne.symm h)]
    exact MeasurableSet.empty

theorem measurable_prod_sigma {α γ ι : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : α × (Σ i, β i) → γ}
    (h : ∀ i, Measurable fun z : α × β i => f (z.1, ⟨i, z.2⟩)) : Measurable f := by
  intro t ht
  have e : f ⁻¹' t = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun z : α × β i => f (z.1, ⟨i, z.2⟩)) ⁻¹' t) := by
    ext ⟨a, ⟨i, b⟩⟩
    rw [Set.mem_iUnion]
    constructor
    · exact fun hz => ⟨i, (a, b), hz, rfl⟩
    · rintro ⟨j, ⟨a', b'⟩, hz, e⟩
      exact e ▸ hz
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigma_mk i)).measurableSet_image.2
      (h i ht)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hP : RuleProperties d C P c₀ cPath)

include hP

/-! ### Measurability of the run law -/

theorem measurable_runState_take {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {w : Ω → Fin m → Attempt d.rules} {lab : Fin m → J} (hw : MeasurableWord w lab)
    {s : Ω → State X Y n} (hs : Measurable s) (k : ℕ) :
    Measurable fun ω => runState (s ω) ((List.ofFn (w ω)).take k) := by
  induction m generalizing k s with
  | zero => simpa [runState] using hs
  | succ m ih =>
    cases k with
    | zero => simpa [runState] using hs
    | succ k =>
      obtain ⟨q, hq, e⟩ := hw 0
      have h1 : Measurable fun ω => attemptMap (w ω 0) (s ω) := by
        have h : Measurable fun ω =>
            attemptMap (⟨lab 0, (q ω).getRight?⟩ : Attempt d.rules) (s ω) :=
          measurable_optionMark hq hs
            (fun o z => attemptMap (⟨lab 0, o⟩ : Attempt d.rules) z) measurable_id
            (hP.normalized (lab 0)).2.2.2.2.1
        exact measurable_of_pointwise h fun ω => by rw [e]
      have h := ih (w := fun ω i => w ω i.succ) (lab := fun i => lab i.succ)
        (fun i => hw i.succ) h1 k
      refine measurable_of_pointwise h fun ω => ?_
      rw [List.ofFn_succ (f := w ω), List.take_succ_cons, runState_cons]

theorem measurable_forwardDensity (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word => d.forwardDensity F z.1 z.2 := by
  classical
  refine measurable_prod_sigma fun s => ?_
  let w : State X Y n × Data d.rules s → Fin s.2.1.val → Attempt d.rules :=
    fun z i => Hist.Word.attempt (rules := d.rules) (budget := d.budget) ⟨s, z.2⟩ i
  have hmark : ∀ i, Measurable fun z : State X Y n × Data d.rules s => z.2.2 i :=
    fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hw : MeasurableWord w fun i => (s.2.2 i).1 :=
    fun i => ⟨fun z => z.2.2 i, hmark i, fun _ => rfl⟩
  have e : ∀ z : State X Y n × Data d.rules s, d.forwardDensity F z.1 ⟨s, z.2⟩ =
      ∏ i : Fin s.2.1.val, if d.index ⟨s, z.2⟩ i ∈ F then
        (if (z.2.2 i).getRight?.isNone then (1 : ℝ) else 0)
      else densOf (w z i) (runState z.1 ((List.ofFn (w z)).take i.val)) := by
    intro z
    unfold StepData.forwardDensity
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : w z i = Hist.Word.attempt (rules := d.rules) (budget := d.budget) ⟨s, z.2⟩ i := rfl
    have h2 : List.ofFn (w z) =
        Hist.Word.attempts (rules := d.rules) (budget := d.budget) ⟨s, z.2⟩ := rfl
    have h3 : (z.2.2 i).getRight?.isNone =
        (Hist.Word.attempt (rules := d.rules) (budget := d.budget) ⟨s, z.2⟩ i).2.isNone := rfl
    dsimp only
    rw [h1, h2, h3]
    unfold densOf
    cases (Hist.Word.attempt (rules := d.rules) (budget := d.budget) ⟨s, z.2⟩ i).2 <;> rfl
  refine measurable_of_pointwise ?_ fun z => (e z).symm
  refine Finset.measurable_prod _ fun i _ => ?_
  have hpre := measurable_runState_take hP hw (s := Prod.fst) measurable_fst i.val
  have hidx : ∀ x y : Data d.rules s, d.index ⟨s, x⟩ i = d.index ⟨s, y⟩ i := by
    intro x y
    have hl : ∀ x : Data d.rules s,
        (Hist.Word.attempts (rules := d.rules) (budget := d.budget) ⟨s, x⟩).map Sigma.fst =
          List.ofFn fun k => (s.2.2 k).1 := by
      intro x
      unfold Hist.Word.attempts
      rw [List.map_ofFn]
      rfl
    have hc : ∀ x : Data d.rules s, labelCount
        ((Hist.Word.attempts (rules := d.rules) (budget := d.budget) ⟨s, x⟩).take i.val)
        (s.2.2 i).1 = ((List.ofFn fun k => (s.2.2 k).1).take i.val).countP
          fun k => decide (k = (s.2.2 i).1) := by
      intro x
      rw [← hl x, ← List.map_take, List.countP_map]
      rfl
    rw [index_eq, index_eq]
    exact Prod.ext rfl (congrArg (· + 1) ((hc x).trans (hc y).symm))
  by_cases h : ∃ x : Data d.rules s, d.index ⟨s, x⟩ i ∈ F
  · obtain ⟨x, hx⟩ := h
    have h1 : ∀ y : Data d.rules s, d.index ⟨s, y⟩ i ∈ F := fun y => hidx x y ▸ hx
    simp only [ite_eq_left (h1 _)]
    exact measurable_optionMark (hmark i) measurable_fst
      (fun o _ => if o.isNone then (1 : ℝ) else 0) measurable_const measurable_const
  · have h1 : ∀ y : Data d.rules s, d.index ⟨s, y⟩ i ∉ F := fun y hy => h ⟨y, hy⟩
    simp only [ite_eq_right (h1 _)]
    exact measurable_densOf hP (j := (s.2.2 i).1) (hmark i) hpre

theorem measurableSet_lastReached (F : Finset (J × ℕ)) :
    MeasurableSet {g : d.Word | d.lastReached F g} := by
  refine measurableSet_sigma fun s => ?_
  have e : Sigma.mk s ⁻¹' {g : d.Word | d.lastReached F g} =
      ⋂ a ∈ F, ⋃ i : Fin s.2.1.val, {x : Data d.rules s |
        d.index ⟨s, x⟩ i = a ∧ d.last ⟨s, x⟩ i ∧ x.2 i ∈ Set.range Sum.inl} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine forall₂_congr fun a _ => exists_congr fun i => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    change (x.2 i).getRight?.isNone = true ↔ _
    cases x.2 i <;> simp
  rw [e]
  refine F.measurableSet_biInter fun a _ => MeasurableSet.iUnion fun i => ?_
  have hidx : ∀ x y : Data d.rules s, d.index ⟨s, x⟩ i = d.index ⟨s, y⟩ i := by
    intro x y
    have hl : ∀ x : Data d.rules s,
        (Hist.Word.attempts (rules := d.rules) (budget := d.budget) ⟨s, x⟩).map Sigma.fst =
          List.ofFn fun k => (s.2.2 k).1 := by
      intro x
      unfold Hist.Word.attempts
      rw [List.map_ofFn]
      rfl
    have hc : ∀ x : Data d.rules s, labelCount
        ((Hist.Word.attempts (rules := d.rules) (budget := d.budget) ⟨s, x⟩).take i.val)
        (s.2.2 i).1 = ((List.ofFn fun k => (s.2.2 k).1).take i.val).countP
          fun k => decide (k = (s.2.2 i).1) := by
      intro x
      rw [← hl x, ← List.map_take, List.countP_map]
      rfl
    rw [index_eq, index_eq]
    exact Prod.ext rfl (congrArg (· + 1) ((hc x).trans (hc y).symm))
  have h1 : MeasurableSet {x : Data d.rules s | d.index ⟨s, x⟩ i = a} := by
    by_cases h : ∃ x : Data d.rules s, d.index ⟨s, x⟩ i = a
    · obtain ⟨x, hx⟩ := h
      exact MeasurableSet.univ.congr (Set.eq_univ_of_forall fun y => (hidx y x).trans hx).symm
    · exact MeasurableSet.empty.congr
        (Set.eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩).symm
  have h2 : MeasurableSet {_x : Data d.rules s | ∀ k : Fin s.2.1.val, i < k →
      (s.2.2 k).1 ≠ (s.2.2 i).1} := MeasurableSet.const _
  have h3 : MeasurableSet {x : Data d.rules s | x.2 i ∈ Set.range Sum.inl} :=
    (measurable_pi_apply i).comp measurable_snd measurableSet_range_inl
  exact h1.inter (h2.inter h3)

theorem forwardDensity_nonneg (F : Finset (J × ℕ)) (r : State X Y n) (g : d.Word) :
    0 ≤ d.forwardDensity F r g := by
  classical
  unfold StepData.forwardDensity
  refine Finset.prod_nonneg fun i _ => ?_
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  split
  · exact ((hP.normalized _).2.2.2.2.2.2.2.1 _).1
  · exact (hP.normalized _).2.2.2.2.2.2.2.2.1 _

/-! ### The input and the omitted density -/

theorem area_probability (hn : 0 < n) : IsProbabilityMeasure d.area := by
  have := isProbabilityMeasure_sphUnif hn
  unfold StepData.area productUnif
  infer_instance

theorem measurable_inWeight : Measurable d.inWeight := by
  classical
  unfold StepData.inWeight
  exact Measurable.ite hP.domains.1.measurableSet
    ((hP.energy.1.const_mul _).exp.mul
      (Finset.measurable_prod _ fun z _ => (hP.cutoff z).1)) measurable_const

/-- The density of the incoming law. -/
def inputDensity (d : StepData X Y (Site R R) J n) (r : State X Y n) : ℝ≥0∞ :=
  (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ * ENNReal.ofReal (d.inWeight r)

theorem input_eq : d.input = d.area.withDensity (inputDensity d) := by
  obtain ⟨hint, _⟩ := hP.normalizer
  have h : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (inWeight_nonneg hP))]
  unfold StepData.input normalize
  rw [h, ← withDensity_smul _ (measurable_inWeight hP).ennreal_ofReal]
  rfl

/-- The density of the omitted law. -/
def omittedDensity (d : StepData X Y (Site R R) J n) (L : Finset J) (E : Set (State X Y n))
    (z : State X Y n × d.Collection) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (if z.1 ∈ d.output ∩ E then
    Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
      (∏ j ∈ Finset.univ \ L, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area)
  else 0)

theorem omittedJoint_eq (L : Finset J) (E : Set (State X Y n)) :
    d.omittedJoint L E = (d.area.prod
      (collectionReference (rules := d.rules) (budget := d.budget) d.cap)).withDensity
        (omittedDensity d L E) := by
  unfold StepData.omittedJoint omittedDensity
  rfl

theorem measurable_omittedDensity (L : Finset J) {E : Set (State X Y n)} (hE : MeasurableSet E)
    (hweight : Measurable (Function.uncurry (d.weight ∅))) :
    Measurable (omittedDensity d L E) := by
  classical
  unfold omittedDensity
  refine (Measurable.ite ((hP.domains.2.2.1.inter hE).preimage measurable_fst) ?_
    measurable_const).ennreal_ofReal
  refine (((?_ : Measurable fun z : State X Y n × d.Collection =>
    Real.exp (-d.b * d.energy z.1)).mul hweight).mul
      (Finset.measurable_prod _ fun j _ => ?_)).div_const _
  · exact ((hP.energy.1.comp measurable_fst).const_mul _).exp
  · exact (hP.normalized j).2.2.1.comp measurable_fst

/-! ### The sum of the forced laws -/

variable (hS : RuleSmooth d C P)
  (hfinish : Measurable fun z : State X Y n × d.Word => z.2.finish z.1)
  (hweight : Measurable (Function.uncurry (d.weight ∅)))
  (hfin : IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap))
  (hint : ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ →
    (∀ j h, g.collection j = Sum.inr h → h.Valid) ∧
      ∀ r, Collection.undo g.collection (runState r g.attempts) = r)
  (hsupp : ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
    Collection.undo γ r ∈ d.inputSupport)
  (hrec : ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
    ∃ g : d.Word, g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ)

/-- The integrand of one forced law over the initial state and the word. -/
def forcedIntegrand (d : StepData X Y (Site R R) J n) (F : Finset (J × ℕ))
    (E : Set (State X Y n)) (f : State X Y n × d.Collection → ℝ≥0∞)
    (z : State X Y n × d.Word) : ℝ≥0∞ :=
  inputDensity d z.1 * (ENNReal.ofReal (d.forwardDensity F z.1 z.2) *
    {z : State X Y n × d.Word | d.lastReached F z.2 ∧ (z.2.finish z.1).1 ∈ d.output ∩ E}.indicator
      (fun z => f (z.2.finish z.1)) z)

include hfinish in
theorem measurableSet_forced (F : Finset (J × ℕ)) {E : Set (State X Y n)}
    (hE : MeasurableSet E) : MeasurableSet
      {z : State X Y n × d.Word | d.lastReached F z.2 ∧ (z.2.finish z.1).1 ∈ d.output ∩ E} :=
  ((measurableSet_lastReached hP F).preimage measurable_snd).inter
    ((hP.domains.2.2.1.inter hE).preimage (measurable_fst.comp hfinish))

include hfinish in
theorem measurable_forcedIntegrand (F : Finset (J × ℕ)) {E : Set (State X Y n)}
    (hE : MeasurableSet E) {f : State X Y n × d.Collection → ℝ≥0∞} (hf : Measurable f) :
    Measurable (forcedIntegrand d F E f) :=
  (((measurable_const.mul (measurable_inWeight hP).ennreal_ofReal).comp measurable_fst).mul
    ((measurable_forwardDensity hP F).ennreal_ofReal.mul
      ((hf.comp hfinish).indicator (measurableSet_forced hP hfinish F hE))))

include hfinish in
theorem lintegral_forcedJoint (hn : 0 < n) (F : Finset (J × ℕ)) {E : Set (State X Y n)}
    (hE : MeasurableSet E) {f : State X Y n × d.Collection → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂d.forcedJoint F E) =
      ∫⁻ z, forcedIntegrand d F E f z ∂d.area.prod
        (wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ}) := by
  have := area_probability hP hn
  have : SFinite (wordReference : Measure d.Word) := by
    have := fun s => shapeMeasure_prob (rules := d.rules) (budget := d.budget)
      (fun j => (hP.normalized j).1) s
    rw [wordReference_eq]
    infer_instance
  have hfD := (measurable_forwardDensity hP F).ennreal_ofReal
  have hind := (hf.comp hfinish).indicator (measurableSet_forced hP hfinish F hE)
  have hw : Measurable (inputDensity d) :=
    measurable_const.mul (measurable_inWeight hP).ennreal_ofReal
  unfold StepData.forcedJoint StepData.runLaw StepData.restrictedRunLaw
  rw [lintegral_map hf hfinish, ← lintegral_indicator (measurableSet_forced hP hfinish F hE),
    lintegral_withDensity_eq_lintegral_mul _ hfD]
  swap
  · exact hind
  have hw1 : Measurable fun z : State X Y n × d.Word => inputDensity d z.1 :=
    hw.comp measurable_fst
  rw [input_eq hP, prod_withDensity_left hw, lintegral_withDensity_eq_lintegral_mul _ hw1]
  swap
  · exact hfD.mul hind
  rfl

include hint hsupp in
/-- The forced integrands of one full word, after the change of variables. -/
theorem lintegral_sum_word (L : Finset J) (K : ℕ)
    (hK : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K)
    {E : Set (State X Y n)} (hE : MeasurableSet E)
    {f : State X Y n × d.Collection → ℝ≥0∞} (hf : Measurable f)
    (g : d.Word) (hv : g.Valid) (hu : g.1.1 = Finset.univ) :
    (∫⁻ r, ∑ a : L → Fin K, forcedIntegrand d (forcedIndices a) E f (r, g) ∂d.area) =
      ∫⁻ r, omittedDensity d L E (r, g.collection) * f (r, g.collection) ∂d.area := by
  classical
  obtain ⟨hgint, hundo⟩ := hint g hv hu
  let H : State X Y n → ℝ≥0∞ := fun r => ∑ a : L → Fin K,
    inputDensity d (undoL g.attempts r) *
      (ENNReal.ofReal (d.forwardDensity (forcedIndices a) (undoL g.attempts r) g) *
        if d.lastReached (forcedIndices a) g ∧ r ∈ d.output ∩ E then f (r, g.collection) else 0)
  have hH : Measurable H := by
    refine Finset.measurable_sum _ fun a _ => Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · exact (measurable_const.mul (measurable_inWeight hP).ennreal_ofReal).comp
        (measurable_undoL_const hP _)
    · exact ((measurable_forwardDensity hP (forcedIndices a)).comp
        ((measurable_undoL_const hP g.attempts).prodMk measurable_const)).ennreal_ofReal
    · exact Measurable.ite ((MeasurableSet.const _).inter (hP.domains.2.2.1.inter hE))
        (hf.comp (measurable_id.prodMk measurable_const)) measurable_const
  have h1 : ∀ r, (∑ a : L → Fin K, forcedIntegrand d (forcedIndices a) E f (r, g)) =
      H (runState r g.attempts) := by
    intro r
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold forcedIntegrand
    rw [undoL_runState, Set.indicator_apply]
    rfl
  rw [lintegral_congr h1, lintegral_runState hP _ H hH]
  refine lintegral_congr fun r => ?_
  unfold omittedDensity
  dsimp only
  by_cases hr : r ∈ d.output ∩ E
  swap
  · have : H r = 0 := Finset.sum_eq_zero fun a _ => by
      rw [ite_eq_right fun h => hr h.2, mul_zero, mul_zero]
    rw [this, ite_eq_right hr, ENNReal.ofReal_zero, zero_mul, zero_mul]
  have h2 : H r = inputDensity d (undoL g.attempts r) * ENNReal.ofReal
      (∑ a : L → Fin K, if d.lastReached (forcedIndices a) g then
        d.forwardDensity (forcedIndices a) (undoL g.attempts r) g else 0) *
      f (r, g.collection) := by
    rw [ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : d.lastReached (forcedIndices a) g
      · rw [ite_eq_left (And.intro h hr), ite_eq_left h, mul_assoc]
      · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h, ENNReal.ofReal_zero, mul_zero,
          mul_zero, zero_mul]
    · intro a _
      split_ifs
      · exact forwardDensity_nonneg hP _ _ _
      · exact le_rfl
  have h3 := sum_forced_identity hP g hv hu hgint hundo hsupp r hr.1 L K hK
  rw [ite_eq_left hr, h2, ENNReal.ofReal_div_of_pos hP.normalizer.2, ← h3,
    ENNReal.ofReal_mul (mul_nonneg (jacL_nonneg hP _ _) (inWeight_nonneg hP _)),
    ENNReal.ofReal_mul (jacL_nonneg hP _ _)]
  unfold inputDensity
  rw [ENNReal.div_eq_inv_mul]
  ring

include hfinish hweight hfin hint hsupp hrec in
theorem omittedJoint_eq_sum (hn : 0 < n) (L : Finset J) (K : ℕ)
    (hK : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K)
    {E : Set (State X Y n)} (hE : MeasurableSet E) :
    d.omittedJoint L E =
      Measure.sum (fun a : L → Fin K => d.forcedJoint (forcedIndices a) E) := by
  have := area_probability hP hn
  have : SFinite (wordReference : Measure d.Word) := by
    have := fun s => shapeMeasure_prob (rules := d.rules) (budget := d.budget)
      (fun j => (hP.normalized j).1) s
    rw [wordReference_eq]
    infer_instance
  have := hfin
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  set Ψ : d.Collection → ℝ≥0∞ := fun γ =>
    ∫⁻ r, omittedDensity d L E (r, γ) * f (r, γ) ∂d.area with hΨdef
  have hD := measurable_omittedDensity hP L hE hweight
  have hΨ : Measurable Ψ := (hD.mul hf).lintegral_prod_left'
  have hne : ∀ γ, Ψ γ ≠ 0 → ∃ r ∈ d.output, d.active ∅ r γ := by
    intro γ hγ
    by_contra h
    refine hγ ((lintegral_congr fun r => ?_).trans lintegral_zero)
    have : omittedDensity d L E (r, γ) = 0 := by
      classical
      unfold omittedDensity
      dsimp only
      split_ifs with hr
      · have hw : d.weight ∅ r γ = 0 := by
          unfold StepData.weight
          exact ite_eq_right fun ha => h ⟨r, hr.1, ha⟩
        rw [hw, mul_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
      · exact ENNReal.ofReal_zero
    rw [this, zero_mul]
  have hwords := lintegral_word_collection (rules := d.rules) (budget := d.budget) hΨ d.cap
    (fun j => (hP.normalized j).1)
    (fun γ hγ => by
      obtain ⟨r, _, ha⟩ := hne γ hγ
      exact ha.2.1)
    (fun γ hγ => by
      obtain ⟨r, hr, ha⟩ := hne γ hγ
      exact hrec r hr γ ha)
  have hR : (∫⁻ z, f z ∂Measure.sum
        (fun a : L → Fin K => d.forcedJoint (forcedIndices a) E)) =
      ∫⁻ γ, Ψ γ ∂collectionReference (rules := d.rules) (budget := d.budget) d.cap := by
    rw [lintegral_sum_measure, tsum_fintype, ← hwords,
      Finset.sum_congr rfl fun a _ => lintegral_forcedJoint hP hfinish hn (forcedIndices a) hE hf,
      ← lintegral_finsetSum _ fun a _ =>
        measurable_forcedIntegrand hP hfinish (forcedIndices a) hE hf,
      lintegral_prod_symm']
    swap
    · exact Finset.measurable_sum _ fun a _ =>
        measurable_forcedIntegrand hP hfinish (forcedIndices a) hE hf
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_fullValid (rules := d.rules)
      (budget := d.budget))] with g hg
    exact lintegral_sum_word hP hint hsupp L K hK hE hf g hg.1 hg.2
  rw [hR, omittedJoint_eq hP, lintegral_withDensity_eq_lintegral_mul _ hD hf]
  exact lintegral_prod_symm' (μ := d.area)
    (ν := collectionReference (rules := d.rules) (budget := d.budget) d.cap) _ (hD.mul hf)

end

end SigmaModel.HistoryForcedLast

namespace SigmaModel

open Compact Hist HistoryForcedLast

/-- `HistoryForcedLast.Stmt` from the run law, the interleaving, the normalisation,
the inverse support and the supported reconstruction. -/
theorem HistoryForcedLast.proof_of (hRun : HistoryRunLaw.Stmt)
    (hInter : HistoryInterleaving.Stmt) (hNorm : HistoryNormalisation.Stmt)
    (hInv : HistoryInverseSupport.Stmt) (hRec : HistorySupportedReconstruction.Stmt) :
    HistoryForcedLast.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d hP hS K hK L E hE
  have hrun := hRun n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS
  have hfinish := (hrun ∅).2.2.2.1
  have hN := hNorm n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS ∅ MeasurableSet.empty
  have hweight : Measurable (Function.uncurry (d.weight ∅)) := hN.2.2.1
  have hundo : Measurable fun z : State X Y n × d.Collection =>
      (Collection.undo z.2 z.1).1 := hN.2.2.2.1
  refine ⟨omittedJoint_eq_sum hP hfinish hweight hN.1
    (hInter n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS)
    (hInv n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS).2.2
    (fun r hr γ ha => by
      obtain ⟨_, g, h1, h2, h3, _⟩ :=
        hRec n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS r hr γ ha
      exact ⟨g, h1, h2, h3⟩)
    (by omega) L K hK hE, fun F => ?_⟩
  have hle : d.forcedJoint F E ≤ (d.runLaw F).map (fun z => z.2.finish z.1) :=
    Measure.map_mono Measure.restrict_le_self hfinish
  refine ⟨hle, ?_⟩
  unfold StepData.restoredFine
  refine (Measure.map_mono hle hundo).trans (le_of_eq ?_)
  have hae : (fun z : State X Y n × d.Word => (Collection.undo (z.2.finish z.1).2
      (z.2.finish z.1).1).1) =ᵐ[d.runLaw F] fun z => z.1.1 := by
    filter_upwards [(hrun F).2.2.2.2] with z hz
    exact congrArg Prod.fst hz.2
  rw [Measure.map_map hundo hfinish, ← (hrun F).2.2.1, Measure.map_map measurable_fst
    measurable_fst]
  exact Measure.map_congr hae

end SigmaModel
