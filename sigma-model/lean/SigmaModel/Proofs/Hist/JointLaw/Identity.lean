module

public import SigmaModel.Proofs.Hist.JointLaw.Codes
public import SigmaModel.Proofs.Hist.JointLaw.Products
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# p.cpt.history/joint, the reference measures (P2:L1785, L1823–1825, L1864)

The product reference of full runs, read on their collections, is the reference
of compatible histories: the priorities outside the histories integrate to one.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {budget : ℕ}
variable (rules : J → MoveRule X Y B block obsBlock n)

instance priorityReference_prob : IsProbabilityMeasure priorityReference :=
  ⟨by simp [priorityReference]⟩

/-- Product uniform priorities of a shape. -/
abbrev prRef (s : Shape J budget) : Measure (s.1 → ℝ) :=
  Measure.pi fun _ : s.1 => priorityReference

/-- Product reference marks of a shape. -/
abbrev mkRef (s : Shape J budget) : Measure (Marks rules s) :=
  Measure.pi (markReference (rules := rules) s)

variable (hμ : ∀ j, IsProbabilityMeasure (rules j).reference)

include hμ in
omit [Fintype J] [LinearOrder J] in
lemma markReference_prob (s : Shape J budget) (i : Fin s.2.1.val) :
    IsProbabilityMeasure (markReference (rules := rules) s i) := by
  unfold markReference
  have := hμ (s.2.2 i).1
  split
  · exact ⟨by rw [Measure.map_apply measurable_inr .univ, preimage_univ, measure_univ]⟩
  · infer_instance

include hμ in
omit [Fintype J] [LinearOrder J] in
lemma mkRef_prob (s : Shape J budget) : IsProbabilityMeasure (mkRef rules s) := by
  have := markReference_prob rules hμ s
  infer_instance

/-- Priorities of a full word as a function of the labels. -/
def fullPriority (p : ↥(Finset.univ : Finset J) → ℝ) (l : J) : ℝ := p ⟨l, Finset.mem_univ l⟩

/-- A word from its shape and variables. -/
def wordMk (s : Shape J budget) (x : (s.1 → ℝ) × Marks rules s) :
    Word rules (budget := budget) := ⟨s, x⟩

omit [Fintype J] [LinearOrder J] in
lemma measurable_wordMk (s : Shape J budget) : Measurable (wordMk rules s) :=
  measurable_sigmaMk (β := fun s : Shape J budget => (s.1 → ℝ) × Marks rules s) s

omit [Fintype J] in
lemma measurable_slot (s : Shape J budget) : Measurable (slot rules s) := by
  unfold slot
  split
  · exact measurable_const
  · exact measurable_inr.comp (measurable_wordMk rules s)

omit [Fintype J] in
lemma measurableSet_first {α : Type*} [MeasurableSpace α] {p : α → J → ℝ}
    (hp : ∀ l, Measurable fun x => p x l) (A : Finset J) (a : J) :
    MeasurableSet {x | First (p x) A a} := by
  have : {x | First (p x) A a} = {_x | a ∈ A} ∩
      ⋂ k ∈ A, ({x | p x a < p x k} ∪ ({x | p x a = p x k} ∩ {_x | a ≤ k})) := by
    ext x
    simp [First]
  rw [this]
  exact (MeasurableSet.const _).inter <| Finset.measurableSet_biInter _ fun k _ =>
    (measurableSet_lt (hp a) (hp k)).union
      ((measurableSet_eq_fun (hp a) (hp k)).inter (MeasurableSet.const _))

lemma measurableSet_good_run {α : Type*} [MeasurableSpace α] {p : α → J → ℝ}
    (hp : ∀ l, Measurable fun x => p x l) (S : Finset J) (L : List (J × Bool)) :
    ∀ A, MeasurableSet {x | Good rules (p x) S A L} := by
  induction L with
  | nil => intro A; exact MeasurableSet.const (A = ∅)
  | cons a L ih =>
    intro A
    exact (measurableSet_first hp A a.1).inter (ih _)

omit [Fintype J] in
lemma measurable_priority (s : Shape J budget) (l : J) :
    Measurable (fun x : (s.1 → ℝ) × Marks rules s =>
      Word.priority (rules := rules) ⟨s, x⟩ l) := by
  unfold Word.priority
  by_cases h : l ∈ s.1
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (X := fun _ : s.1 => ℝ) ⟨l, h⟩).comp measurable_fst
  · simp only [dite_eq_right h]
    exact measurable_const

lemma measurableSet_valid :
    MeasurableSet {g : Word rules (budget := budget) | g.Valid} := by
  rw [measurableSet_sigma_iff]
  intro s
  have : Sigma.mk s ⁻¹' {g : Word rules (budget := budget) | g.Valid} =
      (⋂ j ∈ s.1, ({x | 0 ≤ Word.priority (rules := rules) ⟨s, x⟩ j} ∩
        {x | Word.priority (rules := rules) ⟨s, x⟩ j ≤ 1})) ∩
      (⋂ i, {x | (x.2 i).isRight = (s.2.2 i).2}) ∩
      {x | Good rules (Word.priority (rules := rules) ⟨s, x⟩) s.1 s.1 (outList s.2)} := by
    ext x
    refine (valid_iff rules ⟨s, x⟩).trans ?_
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
  rw [this]
  refine (MeasurableSet.inter ?_ ?_).inter
    (measurableSet_good_run rules (measurable_priority rules s) _ _ _)
  · exact Finset.measurableSet_biInter _ fun j _ =>
      (measurableSet_le measurable_const (measurable_priority rules s j)).inter
        (measurableSet_le (measurable_priority rules s j) measurable_const)
  · refine .iInter fun i => ?_
    have hr : Measurable (fun x : (s.1 → ℝ) × Marks rules s => (x.2 i).isRight) := by
      have h : Measurable (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) :=
        measurable_fun_sum measurable_const measurable_const
      exact h.comp ((measurable_pi_apply i).comp measurable_snd)
    exact hr (measurableSet_singleton _)

/-- The runs on all labels. -/
def fullRuns : Set (Word rules (budget := budget)) := {g | g.Valid ∧ g.1.1 = Finset.univ}

omit [Fintype J] [LinearOrder J] in
lemma measurableSet_shape (T : Set (Shape J budget)) :
    MeasurableSet {g : Word rules (budget := budget) | g.1 ∈ T} := by
  rw [measurableSet_sigma_iff]
  intro s
  exact MeasurableSet.const (s ∈ T)

lemma measurableSet_fullRuns : MeasurableSet (fullRuns rules (budget := budget)) :=
  (measurableSet_valid rules).inter (measurableSet_shape rules {s | s.1 = Finset.univ})

omit [LinearOrder J] in
lemma lintegral_wordReference
    {G : Word rules (budget := budget) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G g ∂wordReference =
      ∑ s : Shape J budget, ∫⁻ x, G ⟨s, x⟩ ∂(prRef s).prod (mkRef rules s) := by
  unfold wordReference
  rw [lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun s _ => lintegral_map hG (measurable_wordMk rules s)

/-- Integrals over full runs, grouped by outcome word. -/
lemma lintegral_fullRuns
    {G : Word rules (budget := budget) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g in fullRuns rules, G g ∂wordReference =
      ∑ o : Out J budget, ∫⁻ x, (fullRuns rules).indicator G ⟨(Finset.univ, o), x⟩
        ∂(prRef (Finset.univ, o)).prod (mkRef rules (Finset.univ, o)) := by
  rw [← lintegral_indicator (measurableSet_fullRuns rules),
    lintegral_wordReference rules (hG.indicator (measurableSet_fullRuns rules)),
    Fintype.sum_prod_type]
  refine Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) fun S _ hS => ?_
  refine Finset.sum_eq_zero fun o _ => ?_
  have : ∀ x : (S → ℝ) × Marks rules (S, o),
      (fullRuns rules).indicator G ⟨(S, o), x⟩ = 0 :=
    fun x => indicator_of_notMem (fun h => hS h.2) _
  simp [this]

/-- The values of the collection slots of a family of codes. -/
def slots (f : J → Shape J budget) (x : ∀ j, ((f j).1 → ℝ) × Marks rules (f j)) :
    Collection rules budget := fun j => slot rules (f j) (x j)

omit [Fintype J] in
lemma measurable_slots (f : J → Shape J budget) : Measurable (slots rules f) :=
  Measurable.of_eval fun j => (measurable_slot rules (f j)).comp (measurable_pi_apply j)

variable (Φ : Collection rules budget → ℝ≥0∞)

/-- The integral over the marks of a family, at given priorities. -/
def markAverage (f : J → Shape J budget) (q : ∀ j, (f j).1 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, Φ (slots rules f fun j => (q j, y j)) ∂Measure.pi fun j => mkRef rules (f j)

/-- The priorities of the histories, read from priorities of all labels. -/
def readPriority (f : J → Shape J budget) (p : ↥(Finset.univ : Finset J) → ℝ) :
    ∀ j, (f j).1 → ℝ := fun _ l => fullPriority p l

omit [LinearOrder J] in
lemma measurable_readPriority (f : J → Shape J budget) :
    Measurable (readPriority (J := J) f) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

variable {Φ}

include hμ in
lemma measurable_markAverage (hΦ : Measurable Φ) (f : J → Shape J budget) :
    Measurable (markAverage rules Φ f) := by
  have := fun j => mkRef_prob rules hμ (f j)
  have hm : Measurable (fun z : (∀ j, (f j).1 → ℝ) × (∀ j, Marks rules (f j)) =>
      Φ (slots rules f fun j => (z.1 j, z.2 j))) :=
    hΦ.comp <| (measurable_slots rules f).comp <| Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  exact hm.lintegral_prod_right'

/-- One outcome word: its priorities and marks separate. -/
lemma lintegral_code (hμ : ∀ j, IsProbabilityMeasure (rules j).reference)
    (hΦ : Measurable Φ) (o : Out J budget) :
    ∫⁻ x, (fullRuns rules).indicator (fun g => Φ g.collection) ⟨(Finset.univ, o), x⟩
        ∂(prRef (Finset.univ, o)).prod (mkRef rules (Finset.univ, o)) =
      ∫⁻ p, {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
          (fun p => markAverage rules Φ (code rules o) (readPriority (code rules o) p)) p
        ∂prRef (budget := budget) (Finset.univ, o) := by
  have := mkRef_prob rules hμ (budget := budget) (Finset.univ, o)
  have := markReference_prob rules hμ (budget := budget) (Finset.univ, o)
  set F := Shape.failures (J := J) (budget := budget) (Finset.univ, o) with hF
  let e : ∀ j, Fin (code rules o j).2.1.val → Fin o.1.val :=
    fun j i => (pos (Finset.univ, o) (owned rules F j)).get i
  have he : Function.Injective fun s : Σ j, Fin (code rules o j).2.1.val => e s.1 s.2 := by
    rintro ⟨j, i⟩ ⟨k, i'⟩ h
    have hj : (o.2 (e j i)).1 ∈ owned rules F j :=
      (mem_pos (Finset.univ, o) _ _).mp (List.get_mem _ _)
    have hk : (o.2 (e k i')).1 ∈ owned rules F k :=
      (mem_pos (Finset.univ, o) _ _).mp (List.get_mem _ _)
    have h' : e j i = e k i' := h
    obtain rfl := owned_disjoint rules hj (h' ▸ hk)
    have hi : i = i' := (pos_nodup _ _).get_inj_iff.mp h'
    subst hi
    rfl
  let mk : Marks rules ((Finset.univ, o) : Shape J budget) →
      ∀ j, Marks rules (code rules o j) := fun m j i => m (e j i)
  have hmk : Measurable mk :=
    Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply (e j i)
  have hmap : (mkRef rules (budget := budget) (Finset.univ, o)).map mk =
      Measure.pi fun j => mkRef rules (code rules o j) :=
    pi_map_reindex_blocks (markReference (rules := rules) (budget := budget) (Finset.univ, o))
      e he
  have hcoll : ∀ x : (↥(Finset.univ : Finset J) → ℝ) × 
      Marks rules ((Finset.univ, o) : Shape J budget),
      Word.collection (rules := rules) (budget := budget) ⟨(Finset.univ, o), x⟩ =
        slots rules (code rules o) fun j =>
          (readPriority (code rules o) x.1 j, mk x.2 j) := by
    intro x
    rw [collection_eq]
    funext j
    refine congrArg (slot rules (code rules o j)) (Prod.ext (funext fun l => ?_) rfl)
    change (if h : (l : J) ∈ (Finset.univ : Finset J) then x.1 ⟨l, h⟩ else 0) = _
    rw [dite_eq_left (Finset.mem_univ _)]
    rfl
  have hae : ∀ᵐ x ∂(prRef (budget := budget) (Finset.univ, o)).prod
      (mkRef rules (Finset.univ, o)),
      (fullRuns rules).indicator (fun g => Φ g.collection) ⟨(Finset.univ, o), x⟩ =
        {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
          (fun p => Φ (slots rules (code rules o) fun j =>
            (readPriority (code rules o) p j, mk x.2 j))) x.1 := by
    have h1 : ∀ᵐ p ∂prRef (budget := budget) (Finset.univ, o),
        ∀ l, p l ∈ Icc (0 : ℝ) 1 := by
      refine ae_all_iff.mpr fun l => ?_
      exact (Measure.quasiMeasurePreserving_eval (fun _ => priorityReference) l).ae
        (ae_restrict_mem measurableSet_Icc)
    have h2 : ∀ᵐ m ∂mkRef rules (budget := budget) (Finset.univ, o),
        ∀ i, (m i).isRight = (o.2 i).2 := by
      refine ae_all_iff.mpr fun i => ?_
      suffices h : ∀ᵐ u ∂markReference (rules := rules) (budget := budget) (Finset.univ, o) i,
          u.isRight = (o.2 i).2 from
        (Measure.quasiMeasurePreserving_eval
          (markReference (rules := rules) (budget := budget) (Finset.univ, o)) i).ae h
      have hr : Measurable (Sum.isRight : Unit ⊕ (rules (o.2 i).1).Mark → Bool) :=
        measurable_fun_sum measurable_const measurable_const
      have hs : MeasurableSet {u : Unit ⊕ (rules (o.2 i).1).Mark |
          u.isRight = (o.2 i).2} := hr (measurableSet_singleton _)
      unfold markReference
      change ∀ᵐ u ∂(if (o.2 i).2 = true then (rules (o.2 i).1).reference.map Sum.inr
        else Measure.dirac (Sum.inl ())), u.isRight = (o.2 i).2
      cases hb : (o.2 i).2
      · rw [ite_eq_right (by simp)]
        rw [hb] at hs
        exact (ae_dirac_iff hs).mpr rfl
      · rw [ite_eq_left rfl]
        rw [hb] at hs
        exact (ae_map_iff measurable_inr.aemeasurable hs).mpr (.of_forall fun _ => rfl)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with x hx1 hx2
    have hprio : Word.priority (rules := rules) (budget := budget)
        ⟨(Finset.univ, o), x⟩ = fullPriority x.1 := by
      funext l
      exact dite_eq_left (Finset.mem_univ l)
    have hiff : (⟨(Finset.univ, o), x⟩ : Word rules (budget := budget)) ∈ fullRuns rules ↔
        Good rules (fullPriority x.1) Finset.univ Finset.univ (outList o) := by
      refine (and_iff_left rfl).trans ((valid_iff rules _).trans ?_)
      rw [hprio]
      exact ⟨fun h => h.2.2, fun h => ⟨fun l _ => hx1 ⟨l, Finset.mem_univ _⟩, hx2, h⟩⟩
    by_cases hg : Good rules (fullPriority x.1) Finset.univ Finset.univ (outList o)
    · rw [indicator_of_mem (hiff.mpr hg), indicator_of_mem (show x.1 ∈
        {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)} from hg), hcoll]
    · rw [indicator_of_notMem (mt hiff.mp hg), indicator_of_notMem (show x.1 ∉
        {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)} from hg)]
  have hset : MeasurableSet
      {p : ↥(Finset.univ : Finset J) → ℝ |
        Good rules (fullPriority p) Finset.univ Finset.univ (outList o)} :=
    measurableSet_good_run rules (p := fullPriority) (fun _ => measurable_pi_apply _) _ _ _
  have hint : Measurable (fun z : (↥(Finset.univ : Finset J) → ℝ) ×
      Marks rules ((Finset.univ, o) : Shape J budget) =>
      {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
        (fun p => Φ (slots rules (code rules o) fun j =>
          (readPriority (code rules o) p j, mk z.2 j))) z.1) := by
    have h : Measurable (fun z : (↥(Finset.univ : Finset J) → ℝ) ×
        Marks rules ((Finset.univ, o) : Shape J budget) =>
        Φ (slots rules (code rules o) fun j =>
          (readPriority (code rules o) z.1 j, mk z.2 j))) :=
      hΦ.comp <| (measurable_slots rules _).comp <| Measurable.of_eval fun j =>
        (((measurable_pi_apply j).comp
          ((measurable_readPriority _).comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (hmk.comp measurable_snd)))
    exact h.indicator (hset.preimage measurable_fst)
  rw [lintegral_congr_ae hae, lintegral_prod _ hint.aemeasurable]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}
  · simp only [indicator_of_mem hp]
    have hm : Measurable (fun y : ∀ j, Marks rules (code rules o j) =>
        Φ (slots rules (code rules o) fun j => (readPriority (code rules o) p j, y j))) :=
      hΦ.comp <| (measurable_slots rules _).comp <| Measurable.of_eval fun j =>
        measurable_const.prodMk (measurable_pi_apply j)
    unfold markAverage
    rw [← hmap, lintegral_map hm hmk]
  · simp only [indicator_of_notMem hp, lintegral_zero]

open Classical in
include hμ in
/-- All outcome words with a given family of codes. -/
lemma sum_fibre (hΦ : Measurable Φ) {cap : ℕ}
    (h1 : ∀ γ, Φ γ ≠ 0 → Collection.Valid cap γ)
    (h2 : ∀ γ, Φ γ ≠ 0 → ∃ g : Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ)
    {f : J → Shape J budget} (hf : Adm f) :
    ∑ o ∈ Finset.univ.filter (fun o => code rules o = f),
        ∫⁻ p, {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
          (fun p => markAverage rules Φ (code rules o) (readPriority (code rules o) p)) p
          ∂Measure.pi (fun _ : (Finset.univ : Finset J) => priorityReference) =
      ∫⁻ x, Φ (slots rules f x)
        ∂Measure.pi (fun j => (prRef (f j)).prod (mkRef rules (f j))) := by
  have := fun j => mkRef_prob rules hμ (f j)
  have hG := measurable_markAverage rules hμ hΦ f
  have hsplit : ∫⁻ x, Φ (slots rules f x)
        ∂Measure.pi (fun j => (prRef (f j)).prod (mkRef rules (f j))) =
      ∫⁻ q, markAverage rules Φ f q ∂Measure.pi (fun j => prRef (f j)) := by
    have h := measurePreserving_piProd (fun j => prRef (f j)) (fun j => mkRef rules (f j))
    have hm : Measurable (fun z : (∀ j, (f j).1 → ℝ) × (∀ j, Marks rules (f j)) =>
        Φ (slots rules f fun j => (z.1 j, z.2 j))) :=
      hΦ.comp <| (measurable_slots rules f).comp <| Measurable.of_eval fun j =>
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
    exact (h.lintegral_comp hm).trans (lintegral_prod _ hm.aemeasurable)
  rw [hsplit]
  by_cases hdis : ∀ j k l, l ∈ (f j).1 → l ∈ (f k).1 → j = k
  swap
  · have hzero : ∀ q, markAverage rules Φ f q = 0 := by
      intro q
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      by_contra h
      exact hdis (family_disjoint (h1 _ h))
    have hr : ∫⁻ q, markAverage rules Φ f q ∂Measure.pi (fun j => prRef (f j)) = 0 :=
      (lintegral_congr hzero).trans lintegral_zero
    rw [hr]
    refine Finset.sum_eq_zero fun o ho => ?_
    obtain rfl := (Finset.mem_filter.mp ho).2
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    exact indicator_apply_eq_zero.mpr fun _ => hzero _
  have he : Function.Injective fun s : Σ j, (f j).1 =>
      (⟨s.2.1, Finset.mem_univ _⟩ : (Finset.univ : Finset J)) := by
    rintro ⟨j, l, hl⟩ ⟨k, l', hl'⟩ h
    obtain rfl : l = l' := congrArg Subtype.val h
    obtain rfl := hdis j k l hl hl'
    rfl
  have hmap : (Measure.pi (fun _ : (Finset.univ : Finset J) => priorityReference)).map
      (readPriority f) = Measure.pi (fun j => prRef (f j)) :=
    pi_map_reindex_blocks (fun _ : (Finset.univ : Finset J) => priorityReference)
      (fun j (l : (f j).1) => ⟨l.1, Finset.mem_univ _⟩) he
  rw [← hmap, lintegral_map hG (measurable_readPriority f)]
  have hterm : ∀ o ∈ Finset.univ.filter (fun o => code rules o = f),
      (∫⁻ p, {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
          (fun p => markAverage rules Φ (code rules o) (readPriority (code rules o) p)) p
          ∂Measure.pi (fun _ : (Finset.univ : Finset J) => priorityReference)) =
        ∫⁻ p, {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)}.indicator
          (fun p => markAverage rules Φ f (readPriority f p)) p
          ∂Measure.pi (fun _ : (Finset.univ : Finset J) => priorityReference) := by
    intro o ho
    obtain rfl := (Finset.mem_filter.mp ho).2
    rfl
  rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum]
  swap
  · exact fun o _ => (hG.comp (measurable_readPriority f)).indicator
      (measurableSet_good_run rules (p := fullPriority) (fun _ => measurable_pi_apply _) _ _ _)
  refine lintegral_congr fun p => ?_
  by_cases h0 : markAverage rules Φ f (readPriority f p) = 0
  · simp [h0]
  obtain ⟨y, hy⟩ : ∃ y : ∀ j, Marks rules (f j),
      Φ (slots rules f fun j => (readPriority f p j, y j)) ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 ((lintegral_congr h).trans lintegral_zero)
  have hx := h1 _ hy
  obtain ⟨g₀, hg₀, hfull, hcoll⟩ := h2 _ hy
  have hp : ∀ j, Good rules (fullPriority p) (f j).1 (f j).1 (outList (f j).2) := by
    intro j
    by_cases hj : (f j).1 = ∅
    · rw [outList_adm hf hj]
      exact hj
    · have h := ((valid_iff rules _).mp (family_history hx hj).1.1).2.2
      refine (good_congr rules (fun l hl => ?_) subset_rfl).mp h
      exact dite_eq_left hl
  obtain ⟨o, ⟨hco, hgo⟩, huniq⟩ :=
    existsUnique_code rules hf hx g₀ hg₀ hfull hcoll (fullPriority p) hp
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hco⟩)]
  · exact indicator_of_mem (show p ∈
      {p | Good rules (fullPriority p) Finset.univ Finset.univ (outList o)} from hgo) _
  · intro o' ho' hne
    refine indicator_of_notMem (fun h => ?_) _
    exact hne (huniq o' ⟨(Finset.mem_filter.mp ho').2, h⟩)

/-! ### The reference of collections -/

/-- The law of one coded slot. -/
def slotReference (s : Shape J budget) : Measure (Unit ⊕ Word rules (budget := budget)) := by
  classical
  exact if s.1 = ∅ → s = emptyShape then ((prRef s).prod (mkRef rules s)).map (slot rules s)
    else 0

include hμ in
omit [Fintype J] in
lemma slotReference_finite (s : Shape J budget) :
    IsFiniteMeasure (slotReference rules s) := by
  have := mkRef_prob rules hμ s
  unfold slotReference
  split <;> infer_instance

/-- The slot values allowed at the label `j`. -/
def slotBox (cap : ℕ) (j : J) : Set (Unit ⊕ Word rules (budget := budget)) :=
  {u | ∀ g, u = Sum.inr g → g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}

lemma measurableSet_history (cap : ℕ) (j : J) :
    MeasurableSet {g : Word rules (budget := budget) |
      g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
  have : {g : Word rules (budget := budget) |
      g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} =
      {g | g.Valid} ∩ {g | g.1 ∈ {s : Shape J budget | (connected rules s.failures ∧
        s.1 = Hist.neighbourhood rules s.failures ∧ s.count ≤ cap) ∧
        j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k}} := by
    ext g
    simp only [Word.IsHistory, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [this]
  exact (measurableSet_valid rules).inter (measurableSet_shape rules _)

lemma measurableSet_slotBox (cap : ℕ) (j : J) :
    MeasurableSet (slotBox rules (budget := budget) cap j) := by
  refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' slotBox rules (budget := budget) cap j = univ :=
      eq_univ_of_forall fun _ _ h => by cases h
    rw [this]
    exact .univ
  · have : Sum.inr ⁻¹' slotBox rules (budget := budget) cap j =
        {g | g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
      ext g
      exact ⟨fun h => h g rfl, fun h g' e => Sum.inr.inj e ▸ h⟩
    rw [this]
    exact measurableSet_history rules cap j

lemma measurableSet_collectionValid (cap : ℕ) :
    MeasurableSet {γ : Collection rules budget | Collection.Valid cap γ} := by
  have hs : ∀ (j : J) (s : Shape J budget),
      MeasurableSet {γ : Collection rules budget |
        γ j ∈ Sum.inr '' {g : Word rules (budget := budget) | g.1 ∈ ({s} : Set _)}} :=
    fun j s => (measurableSet_shape rules {s}).inr_image.preimage (measurable_pi_apply j)
  have : {γ : Collection rules budget | Collection.Valid cap γ} =
      (⋂ j, {γ | γ j ∈ slotBox rules cap j}) ∩
      ⋂ (j : J) (k : J) (_ : j ≠ k) (s : Shape J budget) (t : Shape J budget)
        (_ : ¬ Disjoint s.1 t.1),
        ({γ : Collection rules budget |
          γ j ∈ Sum.inr '' {g : Word rules (budget := budget) | g.1 ∈ ({s} : Set _)}} ∩
        {γ | γ k ∈ Sum.inr '' {g : Word rules (budget := budget) | g.1 ∈ ({t} : Set _)}})ᶜ := by
    ext γ
    simp only [mem_inter_iff, mem_iInter]
    refine and_congr Iff.rfl ⟨fun h j k hjk s t hst hm => ?_, fun h j k g g' hjk hg hg' => ?_⟩
    · obtain ⟨⟨g, hg, e⟩, ⟨g', hg', e'⟩⟩ := hm
      have hg1 : g.1 = s := hg
      have hg2 : g'.1 = t := hg'
      have hc : Disjoint g.1.1 g'.1.1 := h j k g g' hjk e.symm e'.symm
      rw [hg1, hg2] at hc
      exact hst hc
    · by_contra hd
      exact h j k hjk g.1 g'.1 hd ⟨⟨g, rfl, hg.symm⟩, ⟨g', rfl, hg'.symm⟩⟩
  rw [this]
  refine (MeasurableSet.iInter fun j =>
    (measurableSet_slotBox rules cap j).preimage (measurable_pi_apply j)).inter ?_
  exact .iInter fun j => .iInter fun k => .iInter fun _ => .iInter fun s => .iInter fun t =>
    .iInter fun _ => ((hs j s).inter (hs k t)).compl

include hμ in
/-- One slot of the reference of collections, as a sum over codes. -/
lemma slot_factor (cap : ℕ) (j : J) :
    Measure.dirac (Sum.inl ()) +
        ((historyReference (rules := rules) (budget := budget) cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr =
      (∑ s : Shape J budget, slotReference rules s).restrict (slotBox rules cap j) := by
  classical
  have hmin : MeasurableSet {g : Word rules (budget := budget) |
      j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} :=
    measurableSet_shape rules {s | j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k}
  unfold historyReference
  rw [Measure.restrict_restrict hmin]
  refine Measure.ext fun A hA => ?_
  have hbox := measurableSet_slotBox rules (budget := budget) cap j
  have hAb := hA.inter hbox
  rw [Measure.restrict_apply hA, Measure.add_apply, Measure.map_apply measurable_inr hA,
    Measure.restrict_apply (measurable_inr hA), Measure.coe_finsetSum, Finset.sum_apply]
  have hW : wordReference (rules := rules) (budget := budget)
      (Sum.inr ⁻¹' A ∩ ({g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} ∩
        {g | g.IsHistory cap})) =
      ∑ s : Shape J budget, ((prRef s).prod (mkRef rules s))
        (wordMk rules s ⁻¹' (Sum.inr ⁻¹' (A ∩ slotBox rules cap j))) := by
    have hset : Sum.inr ⁻¹' A ∩ ({g : Word rules (budget := budget) |
          j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} ∩ {g | g.IsHistory cap}) =
        Sum.inr ⁻¹' (A ∩ slotBox rules cap j) := by
      ext g
      refine and_congr_right fun _ => ⟨fun h g' e => ?_, fun h => ?_⟩
      · exact Sum.inr.inj e ▸ ⟨h.2, h.1⟩
      · exact ⟨(h g rfl).2, (h g rfl).1⟩
    rw [hset]
    unfold wordReference
    rw [Measure.sum_apply _ (measurable_inr hAb), tsum_fintype]
    exact Finset.sum_congr rfl fun s _ =>
      Measure.map_apply (measurable_wordMk rules s) (measurable_inr hAb)
  rw [hW]
  have hterm : ∀ s : Shape J budget, slotReference rules s (A ∩ slotBox rules cap j) =
      ((prRef s).prod (mkRef rules s))
          (wordMk rules s ⁻¹' (Sum.inr ⁻¹' (A ∩ slotBox rules cap j))) +
        if s = emptyShape then
          Measure.dirac (Sum.inl () : Unit ⊕ Word rules (budget := budget)) A else 0 := by
    intro s
    have := mkRef_prob rules hμ s
    have hempty : s.1 = ∅ → wordMk rules s ⁻¹'
        (Sum.inr ⁻¹' (A ∩ slotBox rules (budget := budget) cap j)) = ∅ := by
      intro h
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h' := (hx.2 ⟨s, x⟩ rfl).1.2.1.1
      have h'' := (hx.2 ⟨s, x⟩ rfl).1.2.2.1
      obtain ⟨l, hl⟩ := h'
      have : l ∈ s.1 := by
        have e : s.1 = Hist.neighbourhood rules s.failures := h''
        rw [e]
        exact Finset.mem_biUnion.mpr ⟨l, hl, self_mem_neighbours rules l⟩
      rw [h] at this
      exact Finset.notMem_empty _ this
    by_cases hs : s.1 = ∅
    · rw [hempty hs, measure_empty, zero_add]
      by_cases he : s = emptyShape
      · have hc : slot rules s = fun _ => Sum.inl () := funext fun x => ite_eq_left hs
        rw [ite_eq_left he, slotReference, ite_eq_left fun _ => he, hc, Measure.map_const,
          measure_univ, one_smul, Measure.dirac_apply' _ hAb, Measure.dirac_apply' _ hA]
        have hin : (Sum.inl () : Unit ⊕ Word rules (budget := budget)) ∈
            slotBox rules cap j := fun _ h => by cases h
        by_cases ha : (Sum.inl () : Unit ⊕ Word rules (budget := budget)) ∈ A
        · rw [indicator_of_mem ha, indicator_of_mem (mem_inter ha hin)]
        · rw [indicator_of_notMem ha, indicator_of_notMem fun h => ha h.1]
      · rw [ite_eq_right he, slotReference, ite_eq_right fun h => he (h hs), Measure.coe_zero,
          Pi.zero_apply]
    · have he : s ≠ emptyShape := fun h => hs (by rw [h]; rfl)
      have hc : slot rules s = fun x => Sum.inr ⟨s, x⟩ := funext fun x => ite_eq_right hs
      rw [ite_eq_right he, add_zero, slotReference, ite_eq_left fun h => absurd h hs,
        Measure.map_apply (measurable_slot rules s) hAb, hc]
      rfl
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), add_comm]

open Classical in
include hμ in
/-- The integral against the reference of collections, expanded over codes. -/
lemma lintegral_collectionReference {cap : ℕ}
    (h1 : ∀ γ, Φ γ ≠ 0 → Collection.Valid cap γ) :
    ∫⁻ γ, Φ γ ∂collectionReference cap =
      ∑ f : J → Shape J budget, ∫⁻ γ, Φ γ ∂Measure.pi fun j => slotReference rules (f j) := by
  have := slotReference_finite rules hμ (budget := budget)
  have hbox := measurableSet_slotBox rules (budget := budget) cap
  have hval := measurableSet_collectionValid rules (budget := budget) cap
  have hfin : IsFiniteMeasure (∑ s : Shape J budget, slotReference rules s) :=
    ⟨by
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _⟩
  have hsub : {γ : Collection rules budget | Collection.Valid cap γ} ⊆
      univ.pi (slotBox rules cap) := fun γ hγ j _ g hg => hγ.1 j g hg
  have hC : collectionReference (rules := rules) (budget := budget) cap =
      (Measure.pi fun _ : J => ∑ s : Shape J budget, slotReference rules s).restrict
        {γ | Collection.Valid cap γ} := by
    unfold collectionReference
    rw [show (fun j : J => Measure.dirac (Sum.inl ()) +
        ((historyReference (rules := rules) (budget := budget) cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr) =
        fun j => (∑ s : Shape J budget, slotReference rules s).restrict (slotBox rules cap j)
      from funext fun j => slot_factor rules hμ cap j]
    rw [← Measure.restrict_pi_pi, Measure.restrict_restrict hval,
      inter_eq_left.mpr hsub]
  rw [hC, setLIntegral_eq_of_support_subset (show Function.support Φ ⊆
    {γ | Collection.Valid cap γ} from fun γ h => h1 γ h),
    pi_finsetSum (fun _ : J => fun s : Shape J budget => slotReference rules s),
    lintegral_finsetSum_measure]

open Classical in
include hμ in
/-- The references of full runs and of compatible histories give the same
integral to every test of realised collections. -/
lemma lintegral_collection (hΦ : Measurable Φ) {cap : ℕ}
    (h1 : ∀ γ, Φ γ ≠ 0 → Collection.Valid cap γ)
    (h2 : ∀ γ, Φ γ ≠ 0 → ∃ g : Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ)
    (hm : Measurable fun g : Word rules (budget := budget) => Φ g.collection) :
    ∫⁻ g in fullRuns rules, Φ g.collection ∂wordReference =
      ∫⁻ γ, Φ γ ∂collectionReference cap := by
  have := slotReference_finite rules hμ (budget := budget)
  rw [lintegral_collectionReference rules hμ h1, lintegral_fullRuns rules hm,
    Finset.sum_congr rfl fun o _ => lintegral_code rules hμ hΦ o,
    ← Finset.sum_fiberwise Finset.univ (code rules (budget := budget))]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Adm f
  · refine (sum_fibre rules hμ hΦ h1 h2 hf).trans ?_
    have := fun j => mkRef_prob rules hμ (f j)
    have hs : (fun j => slotReference rules (f j)) =
        fun j => ((prRef (f j)).prod (mkRef rules (f j))).map (slot rules (f j)) :=
      funext fun j => by
        unfold slotReference
        rw [ite_eq_left (hf j)]
    have hmap : (Measure.pi fun j => (prRef (f j)).prod (mkRef rules (f j))).map
        (slots rules f) =
        Measure.pi fun j => ((prRef (f j)).prod (mkRef rules (f j))).map (slot rules (f j)) :=
      Measure.pi_map_pi fun j => (measurable_slot rules (f j)).aemeasurable
    rw [hs, ← hmap, lintegral_map hΦ (measurable_slots rules f)]
  · have he : Finset.univ.filter (fun o => code rules (budget := budget) o = f) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun o _ h => hf (h ▸ adm_code rules o)
    obtain ⟨j, hj⟩ := not_forall.mp hf
    have h0 : (Measure.pi fun j => slotReference rules (f j)) = 0 := by
      refine Measure.measure_univ_eq_zero.mp ?_
      rw [Measure.pi_univ]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold slotReference
      rw [ite_eq_right hj, Measure.coe_zero, Pi.zero_apply]
    rw [he, Finset.sum_empty, h0, lintegral_zero_measure]

end

end SigmaModel.HistoryJointLaw
