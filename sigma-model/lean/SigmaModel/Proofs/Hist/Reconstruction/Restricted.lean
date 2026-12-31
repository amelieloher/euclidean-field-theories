module

public import SigmaModel.Proofs.Hist.Reconstruction.Measurability
public import SigmaModel.Proofs.Hist.Reconstruction.Words
public import SigmaModel.Proofs.Hist.Reconstruction.Pieces
public import SigmaModel.Statements.Hist.Law

/-!
# `HistoryRestrictedRun.proof_of` (P2:L1781, L4622–4628)

With the labels outside `S` compelled to succeed, a full word is determined by its
restriction to `S` and the priorities of the other labels, and its density is that of the
restriction. Integrating out the dummy successes and their priorities gives the word law on
`S`. The total mass comes from the full run law (`HistoryRunLaw`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryRestrictedRun

open Compact Hist HistorySupportedReconstruction MoveEndCounts

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-! ### Reference measures -/

instance : IsProbabilityMeasure priorityReference :=
  ⟨by simp [priorityReference]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem isProbabilityMeasure_mark (hn : ∀ j, (d.rules j).Normalized) (s : Shape J d.budget)
    (i : Fin s.2.1.val) : IsProbabilityMeasure (markReference (rules := d.rules) s i) := by
  unfold markReference
  split
  · have := (hn (s.2.2 i).1).1
    infer_instance
  · infer_instance

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
/-- The word reference measure, one shape at a time. -/
theorem lintegral_word (hn : ∀ j, (d.rules j).Normalized) {f : d.Word → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ g, f g ∂(wordReference (rules := d.rules) (budget := d.budget)) =
      ∑ s : Shape J d.budget, ∫⁻ p, ∫⁻ m, f ⟨s, (p, m)⟩
        ∂(Measure.pi (markReference (rules := d.rules) s))
        ∂(Measure.pi fun _ : s.1 => priorityReference) := by
  unfold wordReference
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := isProbabilityMeasure_mark hn s
  have hmk : Measurable fun x => f ⟨s, x⟩ := hf.comp (measurable_sigmaMk' s)
  exact (lintegral_map hf (measurable_sigmaMk' s)).trans
    (lintegral_prod _ hmk.aemeasurable)

/-! ### Valid words -/

/-- The priorities of a shape, zero off its labels. -/
def prio (s : Shape J d.budget) (p : s.1 → ℝ) (j : J) : ℝ :=
  if h : j ∈ s.1 then p ⟨j, h⟩ else 0

/-- The marks agree with the flags. -/
def MarkOK (s : Shape J d.budget) (m : Marks d.rules s) : Prop :=
  ∀ i, (m i).isRight = (s.2.2 i).2

/-- Priorities and schedule of a valid word of shape `s`. -/
def Adm (nb : J → Finset J) (s : Shape J d.budget) (P : J → ℝ) : Prop :=
  (∀ j ∈ s.1, 0 ≤ P j ∧ P j ≤ 1) ∧ Sched nb P s.1 (List.ofFn s.2.2)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_prio (s : Shape J d.budget) : Measurable (prio (d := d) s) := by
  refine Measurable.of_eval fun j => ?_
  unfold prio
  by_cases h : j ∈ s.1
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurableSet_adm (nb : J → Finset J) (s : Shape J d.budget) :
    MeasurableSet {P : J → ℝ | Adm (d := d) nb s P} := by
  have h : ∀ j : J, Measurable fun P : J → ℝ => P j := fun j => measurable_pi_apply j
  have h1 : MeasurableSet (⋂ j ∈ s.1, {P : J → ℝ | 0 ≤ P j ∧ P j ≤ 1}) :=
    s.1.measurableSet_biInter fun j _ =>
      (measurableSet_le measurable_const (h j)).inter
        (measurableSet_le (h j) measurable_const)
  have heq : {P : J → ℝ | Adm (d := d) nb s P} =
      (⋂ j ∈ s.1, {P : J → ℝ | 0 ≤ P j ∧ P j ≤ 1}) ∩
        {P | Sched nb P s.1 (List.ofFn s.2.2)} := by
    ext P
    simp [Adm]
  rw [heq]
  exact h1.inter (measurableSet_sched _ _ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_markOK (s : Shape J d.budget) :
    MeasurableSet {m : Marks d.rules s | MarkOK (d := d) s m} := by
  have heq : {m : Marks d.rules s | MarkOK (d := d) s m} =
      ⋂ i, (fun m => m i) ⁻¹' (Sum.isRight ⁻¹' {(s.2.2 i).2}) := by
    ext m
    simp [MarkOK]
  rw [heq]
  refine MeasurableSet.iInter fun i => (measurable_pi_apply i) ?_
  have h : Measurable (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) := by
    have h0 : Measurable fun _ : Unit => false := measurable_const
    have h1 : Measurable fun _ : (d.rules (s.2.2 i).1).Mark => true := measurable_const
    have he : (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) =
        Sum.elim (fun _ => false) fun _ => true := by
      funext x
      cases x <;> rfl
    rw [he]
    exact h0.sumElim h1
  exact h (measurableSet_singleton _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem flags_iff (s : Shape J d.budget) (p : s.1 → ℝ) (m : Marks d.rules s) :
    Flags (rules := d.rules) (budget := d.budget) ⟨s, (p, m)⟩ ↔ MarkOK (d := d) s m := by
  refine forall_congr' fun i => ?_
  change (m i).getRight?.isSome = (s.2.2 i).2 ↔ (m i).isRight = (s.2.2 i).2
  rw [show (m i).getRight?.isSome = (m i).isRight by cases m i <;> rfl]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem valid_mk (s : Shape J d.budget) (p : s.1 → ℝ) (m : Marks d.rules s) :
    Hist.Word.Valid (rules := d.rules) (budget := d.budget) ⟨s, (p, m)⟩ ↔
      MarkOK (d := d) s m ∧ Adm (d := d) (fun j => neighbours d.rules j ∩ s.1) s
        (prio (d := d) s p) := by
  rw [valid_iff, flags_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [tags_eq ((flags_iff s p m).2 h2)] at h3
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [tags_eq ((flags_iff s p m).2 h2)]
    exact h3

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_valid (S : Finset J) :
    MeasurableSet {g : d.Word | g.Valid ∧ g.1.1 = S} := by
  refine measurableSet_sigma_of fun s => ?_
  have heq : Sigma.mk s ⁻¹' {g : d.Word | g.Valid ∧ g.1.1 = S} =
      ({x | MarkOK (d := d) s x.2} ∩
        {x | Adm (d := d) (fun j => neighbours d.rules j ∩ s.1) s (prio (d := d) s x.1)}) ∩
        {_x | s.1 = S} := by
    ext ⟨p, m⟩
    exact and_congr_left' (valid_mk s p m)
  rw [heq]
  exact (((measurableSet_markOK s).preimage measurable_snd).inter
    ((measurableSet_adm _ s).preimage ((measurable_prio s).comp measurable_fst))).inter
    (MeasurableSet.const _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem ae_markOK (hn : ∀ j, (d.rules j).Normalized) (s : Shape J d.budget) :
    ∀ᵐ m ∂(Measure.pi (markReference (rules := d.rules) s)), MarkOK (d := d) s m := by
  have := isProbabilityMeasure_mark hn s
  refine Filter.eventually_all.2 fun i => ?_
  refine (measurePreserving_eval (markReference (rules := d.rules) s) i).quasiMeasurePreserving.ae
    (p := fun x => x.isRight = (s.2.2 i).2) ?_
  have hmeas : MeasurableSet {x : Unit ⊕ (d.rules (s.2.2 i).1).Mark |
      x.isRight = (s.2.2 i).2} := by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · exact MeasurableSet.const (false = (s.2.2 i).2)
    · exact MeasurableSet.const (true = (s.2.2 i).2)
  unfold markReference
  split
  case isTrue h =>
    refine (ae_map_iff measurable_inr.aemeasurable hmeas).2 (ae_of_all _ fun x => ?_)
    exact h.symm
  case isFalse h =>
    refine (ae_dirac_iff hmeas).2 ?_
    exact (Bool.eq_false_iff.2 h).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- An integral over the valid words with label set `S`, one shape at a time. -/
theorem lintegral_valid (hn : ∀ j, (d.rules j).Normalized) (S : Finset J) {f : d.Word → ℝ≥0∞}
    (hf : Measurable f) [∀ s P, Decidable (Adm (d := d) (fun j => neighbours d.rules j ∩ s.1)
      s P)] :
    ∫⁻ g in {g : d.Word | g.Valid ∧ g.1.1 = S}, f g
        ∂(wordReference (rules := d.rules) (budget := d.budget)) =
      ∑ s : Shape J d.budget, if s.1 = S then
        ∫⁻ p, (if Adm (d := d) (fun j => neighbours d.rules j ∩ s.1) s (prio (d := d) s p) then
            ∫⁻ m, f ⟨s, (p, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) s))
          else 0) ∂(Measure.pi fun _ : s.1 => priorityReference)
      else 0 := by
  classical
  have hV := measurableSet_valid (d := d) S
  rw [← lintegral_indicator hV, lintegral_word hn (hf.indicator hV)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hae := ae_markOK hn s
  split
  case isTrue hs =>
    refine lintegral_congr fun p => ?_
    split
    case isTrue ha =>
      refine lintegral_congr_ae (hae.mono fun m hm => ?_)
      exact Set.indicator_of_mem (s := {g : d.Word | g.Valid ∧ g.1.1 = S})
        ⟨(valid_mk s p m).2 ⟨hm, ha⟩, hs⟩ f
    case isFalse ha =>
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun m => ?_)
      exact Set.indicator_of_notMem (s := {g : d.Word | g.Valid ∧ g.1.1 = S})
        (fun h => ha ((valid_mk s p m).1 h.1).2) f
  case isFalse hs =>
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun m => ?_)
    exact Set.indicator_of_notMem (s := {g : d.Word | g.Valid ∧ g.1.1 = S}) (fun h => hs h.2) f

/-! ### Restriction of shapes -/

/-- The positions of a shape whose labels lie in `S`. -/
def pos (S : Finset J) (s : Shape J d.budget) : List (Fin s.2.1.val) :=
  (List.finRange s.2.1.val).filter fun i => decide ((s.2.2 i).1 ∈ S)

/-- The shape of the restriction of any word of shape `s`. -/
def shapeR (S : Finset J) (s : Shape J d.budget) : Shape J d.budget :=
  (S, ⟨⟨(pos (d := d) S s).length, Nat.lt_succ_of_le
      ((List.length_filter_le _ _).trans
        (List.length_finRange.le.trans (Nat.le_of_lt_succ s.2.1.isLt)))⟩,
    fun i => s.2.2 ((pos (d := d) S s).get i)⟩)

/-- The marks of the restriction. -/
def marksR (S : Finset J) (s : Shape J d.budget) (m : Marks d.rules s) :
    Marks d.rules (shapeR (d := d) S s) :=
  fun i => m ((pos (d := d) S s).get i)

/-- The priorities of the restriction. -/
def prioR (S : Finset J) (s : Shape J d.budget) (p : s.1 → ℝ) :
    (shapeR (d := d) S s).1 → ℝ :=
  fun j => prio (d := d) s p j.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem restrict_mk (S : Finset J) (s : Shape J d.budget) (p : s.1 → ℝ) (m : Marks d.rules s) :
    Hist.Word.restrict (rules := d.rules) (budget := d.budget) ⟨s, (p, m)⟩ S =
      ⟨shapeR (d := d) S s, (prioR (d := d) S s p, marksR (d := d) S s m)⟩ := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_restrict (S : Finset J) :
    Measurable fun g : d.Word => g.restrict S := by
  refine measurable_of_sigma fun s => ?_
  change Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
    (⟨shapeR (d := d) S s, (prioR (d := d) S s x.1, marksR (d := d) S s x.2)⟩ : d.Word)
  refine (measurable_sigmaMk' (shapeR (d := d) S s)).comp (Measurable.prodMk ?_ ?_)
  · refine Measurable.of_eval fun j => ?_
    exact (measurable_pi_apply j.1).comp ((measurable_prio s).comp measurable_fst)
  · exact Measurable.of_eval fun i =>
      (measurable_pi_apply ((pos (d := d) S s).get i)).comp measurable_snd

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem ofFn_shapeR (S : Finset J) (s : Shape J d.budget) :
    List.ofFn (shapeR (d := d) S s).2.2 = erase S (List.ofFn s.2.2) := by
  change List.ofFn (fun i : Fin (pos (d := d) S s).length => s.2.2 ((pos (d := d) S s).get i)) = _
  have h : List.ofFn (fun i : Fin (pos (d := d) S s).length =>
      s.2.2 ((pos (d := d) S s).get i)) = (pos (d := d) S s).map s.2.2 := by
    conv_rhs => rw [← List.ofFn_get (pos (d := d) S s), List.map_ofFn]
    rfl
  rw [h]
  unfold erase pos
  rw [List.ofFn_eq_map, List.filter_map]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem shape_ext {budget : ℕ} {s t : Shape J budget} (h1 : s.1 = t.1)
    (h2 : List.ofFn s.2.2 = List.ofFn t.2.2) : s = t := by
  obtain ⟨S, m, f⟩ := s
  obtain ⟨T, k, g⟩ := t
  dsimp only at h1 h2
  have hmk : m = k := Fin.ext (by simpa using congrArg List.length h2)
  subst hmk
  subst h1
  rw [List.ofFn_inj.1 h2]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem pos_injective (S : Finset J) (s : Shape J d.budget) :
    Function.Injective (pos (d := d) S s).get :=
  List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- Marks at the positions outside `S` integrate to one. -/
theorem lintegral_marksR (hn : ∀ j, (d.rules j).Normalized) (S : Finset J)
    (s : Shape J d.budget) {f : Marks d.rules (shapeR (d := d) S s) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ m, f (marksR (d := d) S s m) ∂(Measure.pi (markReference (rules := d.rules) s)) =
      ∫⁻ m, f m ∂(Measure.pi (markReference (rules := d.rules) (shapeR (d := d) S s))) := by
  have := isProbabilityMeasure_mark hn s
  have h := map_pi_reindex (markReference (rules := d.rules) s) (pos (d := d) S s).get
    (pos_injective S s)
  have hm : Measurable (marksR (d := d) S s) :=
    Measurable.of_eval fun i => measurable_pi_apply ((pos (d := d) S s).get i)
  rw [← lintegral_map hf hm]
  exact congrArg (fun μ => ∫⁻ m, f m ∂μ) h

omit [LinearOrder J] in
/-- Priorities of the labels outside the shape integrate to one. -/
theorem lintegral_labels (A : Finset J) {f : (A → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(Measure.pi fun _ : A => priorityReference) =
      ∫⁻ P, f (fun j => P j.1) ∂(Measure.pi fun _ : J => priorityReference) := by
  have h := map_pi_reindex (fun _ : J => priorityReference) (fun j : A => j.1)
    Subtype.val_injective
  have hm : Measurable fun (P : J → ℝ) (j : A) => P j.1 :=
    Measurable.of_eval fun j => measurable_pi_apply j.1
  rw [← lintegral_map hf hm, h]

/-! ### Density -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem forwardDensity_eq (F : Finset (J × ℕ)) (r : State X Y n) (g : d.Word) :
    d.forwardDensity F r g = wt F r [] g.attempts := by
  unfold StepData.forwardDensity Hist.Word.attempts
  rw [← prod_fac F r g.attempt []]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold fac tries StepData.index Hist.Word.attempts
  rw [List.nil_append]
  dsimp only
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split <;> rename_i h <;> split <;> rename_i h'
  all_goals simp_all

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_forwardDensity (hn : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word => d.forwardDensity F z.1 z.2 := by
  refine measurable_prod_sigma fun s => ?_
  let l : List (Source d.rules (State X Y n × ((s.1 → ℝ) × Marks d.rules s))) :=
    List.ofFn fun i => ⟨(s.2.2 i).1, fun x => x.2.2 i⟩
  have hl : ∀ b ∈ l, Measurable b.2 := by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have h := measurable_wt hn F [] l (fun b hb => absurd hb List.not_mem_nil) hl measurable_fst
  have heq : (fun x : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      d.forwardDensity F x.1 ⟨s, x.2⟩) =
      fun x => wt F x.1 ([].map (att x)) (l.map (att x)) := by
    funext x
    rw [forwardDensity_eq]
    refine congrArg (wt F x.1 []) ?_
    simp only [l, List.map_ofFn]
    rfl
  rw [heq]
  exact h

/-! ### One input -/

variable {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The density of a word on `S` times the test function. -/
noncomputable def term (d : StepData X Y (Site R R) J n) (F : Finset (J × ℕ)) (r : State X Y n)
    (ψ : d.Word → ℝ≥0∞) (g : d.Word) : ℝ≥0∞ :=
  ENNReal.ofReal (d.forwardDensity F r g) * ψ g

/-- `term` integrated over the marks of a shape. -/
noncomputable def marked (d : StepData X Y (Site R R) J n) (F : Finset (J × ℕ))
    (r : State X Y n) (ψ : d.Word → ℝ≥0∞) (t : Shape J d.budget) (P : J → ℝ) : ℝ≥0∞ :=
  ∫⁻ m, term d F r ψ ⟨t, (fun j => P j.1, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) t))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_term (hn : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (r : State X Y n) {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (term d F r ψ) := by
  have h := (measurable_forwardDensity (d := d) hn F).comp
    (measurable_prodMk_left (x := r))
  exact h.ennreal_ofReal.mul hψ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_marked_prio (hn : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (r : State X Y n) {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ) (t : Shape J d.budget) :
    Measurable fun q : t.1 → ℝ => ∫⁻ m, term d F r ψ ⟨t, (q, m)⟩
      ∂(Measure.pi (markReference (rules := d.rules) t)) := by
  have := isProbabilityMeasure_mark hn t
  exact Measurable.lintegral_prod_right'
    ((measurable_term hn F r hψ).comp (measurable_sigmaMk' t))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_marked (hn : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (r : State X Y n) {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ) (t : Shape J d.budget) :
    Measurable (marked d F r ψ t) :=
  (measurable_marked_prio hn F r hψ t).comp
    (Measurable.of_eval fun j => measurable_pi_apply j.1)

/-- The failures of the shape are within the count of incoming words. -/
def Counted (d : StepData X Y (Site R R) J n) (C : ℝ) (t : Shape J d.budget) : Prop :=
  ∀ x, ((List.ofFn t.2.2).countP (fun a => a.2 && decide (x ∈ (d.rules a.1).moving)) : ℝ) ≤ C

omit [DecidableEq X] [DecidableEq Y] in
theorem marked_eq_zero (h : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ))
    {r : State X Y n} (hr : r ∈ d.inputSupport) (ψ : d.Word → ℝ≥0∞) {t : Shape J d.budget}
    (ht : ¬ Counted d C t) (Q : J → ℝ) : marked d F r ψ t Q = 0 := by
  refine lintegral_eq_zero_of_ae_eq_zero ((ae_markOK h.normalized t).mono fun m hm => ?_)
  set g : d.Word := ⟨t, (fun j => Q j.1, m)⟩ with hg
  have h0 : d.forwardDensity F r g = 0 := by
    by_contra hne
    apply ht
    rw [forwardDensity_eq] at hne
    have hsup : SupportedWord r g.attempts :=
      supported_of_wt (fun j => (h.normalized j).2.2.2.2.2.2.2.2.1) F r [] _ hne
    intro x
    have hcount := (h.runCount r hr _ hsup).2 x
    have htags : g.attempts.map tag = List.ofFn t.2.2 := tags_eq ((flags_iff t _ m).2 hm)
    rw [← htags, List.countP_map]
    rw [← List.countP_eq_length_filter] at hcount
    exact hcount
  change ENNReal.ofReal (d.forwardDensity F r g) * ψ g = 0
  rw [h0, ENNReal.ofReal_zero, zero_mul]

omit [DecidableEq X] [DecidableEq Y] in
/-- The extension of a shape on `S` by compelled successes. -/
theorem exists_extension (h : RuleProperties d C P c₀ cPath) {S : Finset J}
    {t : Shape J d.budget} (htS : t.1 = S) (ht : Counted d C t) {Q : J → ℝ}
    (hQ : Sched (fun j => neighbours d.rules j ∩ S) Q S (List.ofFn t.2.2)) :
    ∃ s : Shape J d.budget, s.1 = Finset.univ ∧ shapeR (d := d) S s = t ∧
      Out S (List.ofFn s.2.2) ∧
      Sched (neighbours d.rules) Q Finset.univ (List.ofFn s.2.2) := by
  obtain ⟨l, hl, hout, her⟩ := sched_extend (nb := neighbours d.rules) (p := Q) (S := S)
    (A := Finset.univ) (lt := List.ofFn t.2.2) (by rwa [Finset.univ_inter])
  have hfail : ∀ k, (l.countP (fun a => a.2 && decide (a.1 = k)) : ℝ) ≤ C := by
    intro k
    obtain ⟨x, hx⟩ := (h.moving k).1
    have h1 : l.countP (fun a => a.2 && decide (a.1 = k)) =
        (erase S l).countP (fun a => a.2 && decide (a.1 = k)) := by
      unfold erase
      rw [List.countP_filter]
      refine List.countP_congr fun a ha => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, iff_self_and, and_imp]
      intro h2 _
      by_contra hn
      rw [hout a ha hn] at h2
      exact Bool.noConfusion h2
    rw [h1, her]
    refine le_trans (Nat.cast_le.2 (List.countP_mono_left fun a _ ha => ?_)) (ht x)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨ha.1, ha.2 ▸ hx⟩
  have hlen : l.length ≤ d.budget := by
    have h1 := sched_length_le hl self_mem_neighbours mem_neighbours_comm
      (zero_le_one.trans h.positive.1) (fun j => (d.rules j).moving.card)
      (fun j => Finset.card_pos.2 (h.moving j).1) hfail
    exact_mod_cast h1.trans h.cap.2.1
  let s : Shape J d.budget := (Finset.univ, ⟨⟨l.length, Nat.lt_succ_of_le hlen⟩, l.get⟩)
  have hs : List.ofFn s.2.2 = l := List.ofFn_get l
  refine ⟨s, rfl, shape_ext htS.symm ?_, hs.symm ▸ hout, hs.symm ▸ hl⟩
  rw [ofFn_shapeR, hs, her]

omit [DecidableEq X] [DecidableEq Y] in
open Classical in
/-- The full shapes with restriction `t` have the total weight of the schedule of `t`. -/
theorem sum_fiber (h : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ)) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (ψ : d.Word → ℝ≥0∞) (S : Finset J) (t : Shape J d.budget)
    {Q : J → ℝ} (hQ : ∀ j, 0 ≤ Q j ∧ Q j ≤ 1) :
    (∑ s with shapeR (d := d) S s = t,
      if s.1 = Finset.univ ∧ Out S (List.ofFn s.2.2) ∧
          Adm (d := d) (neighbours d.rules) s Q then marked d F r ψ (shapeR (d := d) S s) Q
      else 0) =
      if t.1 = S ∧ Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t Q then
        marked d F r ψ t Q else 0 := by
  by_cases hK : marked d F r ψ t Q = 0
  · rw [hK, ite_self]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [(Finset.mem_filter.1 hs).2, hK, ite_self]
  have htc : Counted d C t := by
    by_contra hn
    exact hK (marked_eq_zero h F hr ψ hn Q)
  have hnec : ∀ s, shapeR (d := d) S s = t → s.1 = Finset.univ → Out S (List.ofFn s.2.2) →
      Adm (d := d) (neighbours d.rules) s Q →
      t.1 = S ∧ Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t Q := by
    intro s hst hu ho ha
    have htS : t.1 = S := hst ▸ rfl
    refine ⟨htS, fun j _ => hQ j, ?_⟩
    have h1 := sched_erase (S := S) ha.2 ho
    rw [hu, Finset.univ_inter, ← ofFn_shapeR (d := d), hst] at h1
    rw [htS]
    exact h1
  split
  case isTrue hD =>
    obtain ⟨htS, ha⟩ := hD
    have hsched := ha.2
    rw [htS] at hsched
    obtain ⟨s₀, hu, hst, ho, hsc⟩ := exists_extension h htS htc hsched
    have hC : s₀.1 = Finset.univ ∧ Out S (List.ofFn s₀.2.2) ∧
        Adm (d := d) (neighbours d.rules) s₀ Q := ⟨hu, ho, fun j _ => hQ j, hu.symm ▸ hsc⟩
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left hC, hst]
    · intro s hs hne
      refine ite_eq_right fun hs' => hne (shape_ext (hs'.1.trans hu.symm) ?_)
      have h1 := hs'.2.2.2
      rw [hs'.1] at h1
      refine sched_unique h1 hsc hs'.2.1 ho ?_
      rw [← ofFn_shapeR (d := d), ← ofFn_shapeR (d := d), (Finset.mem_filter.1 hs).2, hst]
    · intro hn
      exact (hn (by simp only [Finset.mem_filter, Finset.mem_univ, hst, and_self])).elim
  case isFalse hD =>
    refine Finset.sum_eq_zero fun s hs => ite_eq_right fun hs' => hD ?_
    exact hnec s (Finset.mem_filter.1 hs).2 hs'.1 hs'.2.1 hs'.2.2

omit [DecidableEq X] [DecidableEq Y] in
open Classical in
/-- The contribution of a full shape, after the dummy successes are integrated out. -/
theorem full_shape (h : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ)) (r : State X Y n)
    {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ) (S : Finset J) (s : Shape J d.budget)
    (hs : s.1 = Finset.univ) :
    ∫⁻ p, (if Adm (d := d) (fun j => neighbours d.rules j ∩ s.1) s (prio (d := d) s p) then
        ∫⁻ m, term d (F ∪ d.forceOutside S) r (fun g => ψ (g.restrict S)) ⟨s, (p, m)⟩
          ∂(Measure.pi (markReference (rules := d.rules) s))
      else 0) ∂(Measure.pi fun _ : s.1 => priorityReference) =
      ∫⁻ Q, (if s.1 = Finset.univ ∧ Out S (List.ofFn s.2.2) ∧
          Adm (d := d) (neighbours d.rules) s Q then marked d F r ψ (shapeR (d := d) S s) Q
        else 0) ∂(Measure.pi fun _ : J => priorityReference) := by
  have hn := h.normalized
  have hnb : (fun j => neighbours d.rules j ∩ s.1) = neighbours d.rules := by
    funext j
    rw [hs, Finset.inter_univ]
  rw [hnb]
  have hinner : ∀ p, (∫⁻ m, term d (F ∪ d.forceOutside S) r (fun g => ψ (g.restrict S))
        ⟨s, (p, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) s))) =
      if Out S (List.ofFn s.2.2) then
        ∫⁻ m, term d F r ψ ⟨shapeR (d := d) S s, (prioR (d := d) S s p, m)⟩
          ∂(Measure.pi (markReference (rules := d.rules) (shapeR (d := d) S s)))
      else 0 := by
    intro p
    have hae : ∀ᵐ m ∂(Measure.pi (markReference (rules := d.rules) s)),
        term d (F ∪ d.forceOutside S) r (fun g => ψ (g.restrict S)) ⟨s, (p, m)⟩ =
          if Out S (List.ofFn s.2.2) then
            term d F r ψ ⟨shapeR (d := d) S s, (prioR (d := d) S s p, marksR (d := d) S s m)⟩
          else 0 := by
      refine (ae_markOK hn s).mono fun m hm => ?_
      set g : d.Word := ⟨s, (p, m)⟩ with hg
      have htags : g.attempts.map tag = List.ofFn s.2.2 := tags_eq ((flags_iff s p m).2 hm)
      have hpass : Passes S g.attempts ↔ Out S (List.ofFn s.2.2) := by
        rw [← htags]
        unfold Passes Out
        rw [List.forall_mem_map]
        refine forall₂_congr fun a _ => imp_congr_right fun _ => ?_
        change a.2 = none ↔ a.2.isSome = false
        cases a.2 <;> simp
      have hlen : ([] : List (Attempt d.rules)).length + g.attempts.length ≤ d.budget := by
        rw [List.length_nil, Nat.zero_add, length_attempts]
        exact Nat.le_of_lt_succ s.2.1.isLt
      have hdens : d.forwardDensity (F ∪ d.forceOutside S) r g =
          if Out S (List.ofFn s.2.2) then d.forwardDensity F r (g.restrict S) else 0 := by
        rw [forwardDensity_eq, forwardDensity_eq, attempts_restrict]
        unfold StepData.forceOutside
        rw [wt_erase F S r [] g.attempts (fun a ha => absurd ha List.not_mem_nil) hlen]
        exact ite_congr (propext hpass) (fun _ => rfl) fun _ => rfl
      change ENNReal.ofReal (d.forwardDensity (F ∪ d.forceOutside S) r g) *
          ψ (g.restrict S) = _
      rw [hdens]
      split
      · rfl
      · rw [ENNReal.ofReal_zero, zero_mul]
    rw [lintegral_congr_ae hae]
    split
    · exact lintegral_marksR hn S s
        (f := fun m => term d F r ψ ⟨shapeR (d := d) S s, (prioR (d := d) S s p, m)⟩)
        ((measurable_term hn F r hψ).comp
          ((measurable_sigmaMk' (shapeR (d := d) S s)).comp measurable_prodMk_left))
    · exact lintegral_zero
  simp only [hinner]
  have hmeas : Measurable fun p : s.1 → ℝ =>
      if Adm (d := d) (neighbours d.rules) s (prio (d := d) s p) then
        (if Out S (List.ofFn s.2.2) then
          ∫⁻ m, term d F r ψ ⟨shapeR (d := d) S s, (prioR (d := d) S s p, m)⟩
            ∂(Measure.pi (markReference (rules := d.rules) (shapeR (d := d) S s)))
        else 0)
      else 0 := by
    refine Measurable.ite ((measurableSet_adm _ s).preimage (measurable_prio s)) ?_
      measurable_const
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (measurable_marked_prio hn F r hψ (shapeR (d := d) S s)).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j.1).comp (measurable_prio s))
  rw [lintegral_labels s.1 hmeas]
  refine lintegral_congr fun Q => ?_
  have hp : prio (d := d) s (fun j => Q j.1) = Q := by
    funext j
    exact dite_eq_left (hs.symm ▸ Finset.mem_univ j)
  have hpr : prioR (d := d) S s (fun j => Q j.1) = fun j => Q j.1 := by
    funext j
    exact congrFun hp j.1
  rw [hp, hpr, ite_and, ite_and, ite_eq_left hs]
  change _ = ite _ (ite _ (marked d F r ψ (shapeR (d := d) S s) Q) 0) 0
  unfold marked
  split <;> split <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
open Classical in
/-- The contribution of a shape on `S`, over the priorities of all labels. -/
theorem part_shape (h : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ)) (r : State X Y n)
    {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ) (t : Shape J d.budget) :
    ∫⁻ p, (if Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t (prio (d := d) t p) then
        ∫⁻ m, term d F r ψ ⟨t, (p, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) t))
      else 0) ∂(Measure.pi fun _ : t.1 => priorityReference) =
      ∫⁻ Q, (if Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t Q then
        marked d F r ψ t Q else 0) ∂(Measure.pi fun _ : J => priorityReference) := by
  have hn := h.normalized
  have hmeas : Measurable fun p : t.1 → ℝ =>
      if Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t (prio (d := d) t p) then
        ∫⁻ m, term d F r ψ ⟨t, (p, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) t))
      else 0 :=
    Measurable.ite ((measurableSet_adm _ t).preimage (measurable_prio t))
      (measurable_marked_prio hn F r hψ t) measurable_const
  rw [lintegral_labels t.1 hmeas]
  refine lintegral_congr fun Q => ?_
  have hp : ∀ j ∈ t.1, prio (d := d) t (fun j => Q j.1) j = Q j :=
    fun j hj => dite_eq_left hj
  have hcl : ∀ a ∈ List.ofFn t.2.2, a.2 = true → neighbours d.rules a.1 ∩ t.1 ⊆ t.1 :=
    fun _ _ _ => Finset.inter_subset_right
  have hiff : Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t
      (prio (d := d) t fun j => Q j.1) ↔
      Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t Q := by
    refine and_congr (forall₂_congr fun j hj => by rw [hp j hj]) ?_
    exact ⟨sched_congr_p hp subset_rfl hcl,
      sched_congr_p (fun j hj => (hp j hj).symm) subset_rfl hcl⟩
  exact ite_congr (propext hiff) (fun _ => rfl) fun _ => rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Erasing the compelled successes, for one supported input. -/
theorem lintegral_erase (h : RuleProperties d C P c₀ cPath) (F : Finset (J × ℕ))
    {r : State X Y n} (hr : r ∈ d.inputSupport) {ψ : d.Word → ℝ≥0∞} (hψ : Measurable ψ)
    (S : Finset J) :
    ∫⁻ g in {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ},
        term d (F ∪ d.forceOutside S) r (fun g => ψ (g.restrict S)) g
        ∂(wordReference (rules := d.rules) (budget := d.budget)) =
      ∫⁻ g in {g : d.Word | g.Valid ∧ g.1.1 = S}, term d F r ψ g
        ∂(wordReference (rules := d.rules) (budget := d.budget)) := by
  classical
  have hn := h.normalized
  rw [lintegral_valid hn _ (measurable_term (ψ := fun g => ψ (g.restrict S)) hn _ r
      (hψ.comp (measurable_restrict S))),
    lintegral_valid hn _ (measurable_term hn F r hψ)]
  have hfull : ∀ s : Shape J d.budget,
      (if s.1 = Finset.univ then
        ∫⁻ p, (if Adm (d := d) (fun j => neighbours d.rules j ∩ s.1) s (prio (d := d) s p) then
            ∫⁻ m, term d (F ∪ d.forceOutside S) r (fun g => ψ (g.restrict S)) ⟨s, (p, m)⟩
              ∂(Measure.pi (markReference (rules := d.rules) s))
          else 0) ∂(Measure.pi fun _ : s.1 => priorityReference)
      else 0) =
      ∫⁻ Q, (if s.1 = Finset.univ ∧ Out S (List.ofFn s.2.2) ∧
          Adm (d := d) (neighbours d.rules) s Q then marked d F r ψ (shapeR (d := d) S s) Q
        else 0) ∂(Measure.pi fun _ : J => priorityReference) := by
    intro s
    split
    case isTrue hs => exact full_shape h F r hψ S s hs
    case isFalse hs =>
      exact (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun Q =>
        ite_eq_right fun h' => hs h'.1)).symm
  have hpart : ∀ t : Shape J d.budget,
      (if t.1 = S then
        ∫⁻ p, (if Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t (prio (d := d) t p) then
            ∫⁻ m, term d F r ψ ⟨t, (p, m)⟩ ∂(Measure.pi (markReference (rules := d.rules) t))
          else 0) ∂(Measure.pi fun _ : t.1 => priorityReference)
      else 0) =
      ∫⁻ Q, (if t.1 = S ∧ Adm (d := d) (fun j => neighbours d.rules j ∩ t.1) t Q then
        marked d F r ψ t Q else 0) ∂(Measure.pi fun _ : J => priorityReference) := by
    intro t
    split
    case isTrue ht =>
      rw [part_shape h F r hψ t]
      exact lintegral_congr fun Q => ite_congr (propext (and_iff_right ht).symm)
        (fun _ => rfl) fun _ => rfl
    case isFalse ht =>
      exact (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun Q =>
        ite_eq_right fun h' => ht h'.1)).symm
  rw [Finset.sum_congr rfl fun s _ => hfull s, Finset.sum_congr rfl fun t _ => hpart t,
    ← lintegral_finsetSum, ← lintegral_finsetSum]
  · have hae : ∀ᵐ Q ∂(Measure.pi fun _ : J => priorityReference),
        ∀ j, 0 ≤ Q j ∧ Q j ≤ 1 := by
      refine Filter.eventually_all.2 fun j => ?_
      exact (measurePreserving_eval (fun _ : J => priorityReference)
        j).quasiMeasurePreserving.ae (p := fun x => 0 ≤ x ∧ x ≤ 1)
        (ae_restrict_mem measurableSet_Icc)
    refine lintegral_congr_ae (hae.mono fun Q hQ => ?_)
    dsimp only
    rw [← Finset.sum_fiberwise Finset.univ (shapeR (d := d) S)]
    exact Finset.sum_congr rfl fun t _ => sum_fiber h F hr ψ S t hQ
  · intro t _
    refine Measurable.ite ?_ (measurable_marked hn F r hψ t) measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_adm _ t)
  · intro s _
    refine Measurable.ite ?_ (measurable_marked hn F r hψ _) measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_adm _ s))

/-! ### The law -/

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_inWeight (h : RuleProperties d C P c₀ cPath) : Measurable d.inWeight := by
  classical
  unfold StepData.inWeight
  refine Measurable.ite h.domains.1.measurableSet ?_ measurable_const
  exact ((measurable_const.mul h.energy.1).exp).mul
    (Finset.measurable_prod _ fun z _ => (h.cutoff z).1)

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_input (h : RuleProperties d C P c₀ cPath) :
    ∀ᵐ r ∂d.input, r ∈ d.inputSupport := by
  unfold StepData.input normalize
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff (measurable_inWeight h).ennreal_ofReal).2
    (ae_of_all _ fun r hr => subset_closure ?_)
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hr)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem sFinite_input (hn : 0 < n) : SFinite d.input := by
  have := isProbabilityMeasure_sphUnif hn
  have h1 : SFinite d.area := by
    unfold StepData.area productUnif
    infer_instance
  unfold StepData.input normalize
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
/-- The restricted law is an iterated integral. -/
theorem lintegral_restricted (h : RuleProperties d C P c₀ cPath) (hn3 : 0 < n)
    (S : Finset J) (F : Finset (J × ℕ)) {φ : State X Y n × d.Word → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂d.restrictedRunLaw S F =
      ∫⁻ r, ∫⁻ g in {g : d.Word | g.Valid ∧ g.1.1 = S}, term d F r (fun g => φ (r, g)) g
        ∂(wordReference (rules := d.rules) (budget := d.budget)) ∂d.input := by
  have := sFinite_input (d := d) hn3
  have hD : Measurable fun z : State X Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity F z.1 z.2) :=
    (measurable_forwardDensity h.normalized F).ennreal_ofReal
  have hw : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    have : ∀ s : Shape J d.budget, ∀ i, IsProbabilityMeasure
        (markReference (rules := d.rules) s i) :=
      fun s => isProbabilityMeasure_mark h.normalized s
    infer_instance
  unfold StepData.restrictedRunLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hφ]
  exact lintegral_prod _ (hD.mul hφ).aemeasurable

omit [DecidableEq X] [DecidableEq Y] in
/-- Compelling the labels outside `S` and erasing them gives the law on `S`. -/
theorem map_runLaw (h : RuleProperties d C P c₀ cPath) (hn3 : 0 < n) (S : Finset J)
    (F : Finset (J × ℕ)) :
    (d.runLaw (F ∪ d.forceOutside S)).map (fun z => (z.1, z.2.restrict S)) =
      d.restrictedRunLaw S F := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hΦ : Measurable fun z : State X Y n × d.Word => (z.1, z.2.restrict S) :=
    measurable_fst.prodMk ((measurable_restrict S).comp measurable_snd)
  rw [lintegral_map hφ hΦ]
  unfold StepData.runLaw
  rw [lintegral_restricted (φ := fun z => φ (z.1, z.2.restrict S)) h hn3 _ _ (hφ.comp hΦ),
    lintegral_restricted h hn3 S F hφ]
  refine lintegral_congr_ae ((ae_input h).mono fun r hr => ?_)
  exact lintegral_erase (ψ := fun g => φ (r, g)) h F hr
    (hφ.comp measurable_prodMk_left) S

end SigmaModel.HistoryRestrictedRun

namespace SigmaModel

open Compact Hist HistoryRestrictedRun

/-- P2:L1781, L4622–4628, from the full run law. -/
theorem HistoryRestrictedRun.proof_of (hlaw : HistoryRunLaw.Stmt) :
    HistoryRestrictedRun.Stmt := by
  intro n hn C P c₀ cPath hC hc hp R hR _ X Y J _ _ _ _ _ _ d h hs S F
  have hfull := hlaw n hn C P c₀ cPath hC hc hp R hR X Y J d h hs (F ∪ d.forceOutside S)
  have hmap := map_runLaw h (by omega) S F
  have hΦ : Measurable fun z : State X Y n × d.Word => (z.1, z.2.restrict S) :=
    measurable_fst.prodMk ((measurable_restrict S).comp measurable_snd)
  have := hfull.1
  refine ⟨?_, ?_, hmap⟩
  · rw [← hmap]
    infer_instance
  · rw [← hmap, Measure.map_map measurable_fst hΦ]
    exact hfull.2.2.1

end SigmaModel
