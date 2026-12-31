module

public import SigmaModel.Proofs.Hist.Rotation.Chart

/-!
# Transport of marks, words and collections under a rotation (P2:L1769, L2993)

For `HistoryRotation`. A measure preserving change of the marks at every label induces a
measurable equivalence of words and of collections which preserves their reference measures
and their validity, and commutes with the inverse histories.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRotation

noncomputable section

variable {X Y B J : Type} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}
  (e : ∀ j, (rules j).Mark ≃ᵐ (rules j).Mark)

/-- Change the mark of a failed attempt. -/
def mapAttempt (a : Attempt rules) : Attempt rules := ⟨a.1, a.2.map (e a.1)⟩

/-- Change all marks of a word. -/
def mapWord (g : Word rules (budget := budget)) : Word rules (budget := budget) :=
  ⟨g.1, (g.2.1, fun i => Sum.map id (e (g.1.2.2 i).1) (g.2.2 i))⟩

/-- Change all marks of a collection. -/
def mapCollection (γ : Collection rules budget) : Collection rules budget :=
  fun j => Sum.map id (mapWord e) (γ j)

theorem attempt_mapWord (g : Word rules (budget := budget)) (i : Fin g.1.2.1.val) :
    (mapWord e g).attempt i = mapAttempt e (g.attempt i) := by
  unfold mapWord mapAttempt Word.attempt
  dsimp only
  cases g.2.2 i <;> rfl

theorem attempts_mapWord (g : Word rules (budget := budget)) :
    (mapWord e g).attempts = g.attempts.map (mapAttempt e) := by
  unfold Word.attempts
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (attempt_mapWord e g))

section Order

variable [Fintype J] [LinearOrder J]

theorem pending_mapWord (g : Word rules (budget := budget)) (k : ℕ) :
    (mapWord e g).pending k = g.pending k := by
  unfold Word.pending
  rw [attempts_mapWord, ← List.map_take, List.foldl_map]
  have h1 : (mapWord e g).1.1 = g.1.1 := (rfl)
  rw [h1]
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a <;> rfl

theorem valid_mapWord (g : Word rules (budget := budget)) :
    (mapWord e g).Valid ↔ g.Valid := by
  have hp : ∀ j, (mapWord e g).priority j = g.priority j := fun _ => (rfl)
  have h1 : ∀ i : Fin g.1.2.1.val, ((mapWord e g).attempt i).1 = (g.attempt i).1 :=
    fun _ => (rfl)
  have h2 : ∀ i : Fin g.1.2.1.val,
      ((mapWord e g).attempt i).2.isSome = (g.attempt i).2.isSome := fun i => by
    rw [attempt_mapWord]
    exact Option.isSome_map
  change ((∀ j ∈ g.1.1, 0 ≤ (mapWord e g).priority j ∧ (mapWord e g).priority j ≤ 1) ∧
    (∀ i : Fin g.1.2.1.val,
      ((mapWord e g).attempt i).1 ∈ (mapWord e g).pending i.val ∧
      (((mapWord e g).attempt i).2.isSome = (g.1.2.2 i).2) ∧
      ∀ k ∈ (mapWord e g).pending i.val,
        (mapWord e g).priority ((mapWord e g).attempt i).1 < (mapWord e g).priority k ∨
          ((mapWord e g).priority ((mapWord e g).attempt i).1 = (mapWord e g).priority k ∧
            ((mapWord e g).attempt i).1 ≤ k)) ∧
    (mapWord e g).pending g.1.2.1.val = ∅) ↔ _
  simp only [hp, h1, h2, pending_mapWord]
  exact Iff.rfl

theorem isHistory_mapWord (cap : ℕ) (g : Word rules (budget := budget)) :
    (mapWord e g).IsHistory cap ↔ g.IsHistory cap := by
  unfold Word.IsHistory
  rw [valid_mapWord]
  exact Iff.rfl

omit [LinearOrder J] in
theorem members_mapCollection (γ : Collection rules budget) :
    members (mapCollection e γ) = members γ := by
  unfold members mapCollection
  simp only [Sum.isRight_map]

theorem memberList_mapCollection (γ : Collection rules budget) :
    memberList (mapCollection e γ) = (memberList γ).map (mapWord e) := by
  unfold memberList
  rw [members_mapCollection, List.map_filterMap]
  refine congrArg (fun f => List.filterMap f _) (funext fun j => ?_)
  unfold mapCollection
  cases γ j <;> rfl

theorem valid_mapCollection (cap : ℕ) (γ : Collection rules budget) :
    Collection.Valid cap (mapCollection e γ) ↔ Collection.Valid cap γ := by
  have hsome : ∀ j (g : Word rules (budget := budget)),
      mapCollection e γ j = Sum.inr g ↔ ∃ h, γ j = Sum.inr h ∧ mapWord e h = g := by
    intro j g
    unfold mapCollection
    cases γ j <;> simp
  constructor
  · refine fun h => ⟨fun j g hg => ?_, fun j k g g' hjk hg hg' => ?_⟩
    · have h' := h.1 j (mapWord e g) ((hsome j (mapWord e g)).mpr ⟨g, hg, (rfl)⟩)
      exact ⟨(isHistory_mapWord e cap g).mp h'.1, h'.2⟩
    · exact h.2 j k (mapWord e g) (mapWord e g') hjk
        ((hsome j (mapWord e g)).mpr ⟨g, hg, (rfl)⟩)
        ((hsome k (mapWord e g')).mpr ⟨g', hg', (rfl)⟩)
  · refine fun h => ⟨fun j g hg => ?_, fun j k g g' hjk hg hg' => ?_⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := (hsome j g).mp hg
      have h' := h.1 j g₀ hg₀
      exact ⟨(isHistory_mapWord e cap g₀).mpr h'.1, h'.2⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := (hsome j g).mp hg
      obtain ⟨g₁, hg₁, rfl⟩ := (hsome k g').mp hg'
      exact h.2 j k g₀ g₁ hjk hg₀ hg₁

end Order

section Equivariant

variable (a : Amb n ≃ₗᵢ[ℝ] Amb n)

/-- Rotate both parts of a state. -/
def rotState (r : State X Y n) : State X Y n := (rotConfig a r.1, rotConfig a r.2)

variable (he : ∀ j mark (r : State X Y n),
  (rules j).map (e j mark) (rotState a r) = rotState a ((rules j).map mark r))

include he

theorem symm_rot (j : J) (mark : (rules j).Mark) (r : State X Y n) :
    ((rules j).map (e j mark)).symm (rotState a r) =
      rotState a (((rules j).map mark).symm r) := by
  rw [Equiv.symm_apply_eq]
  refine Eq.trans ?_ (he j mark _).symm
  rw [Equiv.apply_symm_apply]

theorem back_map (l : List (Attempt rules)) (z : State X Y n) :
    back (l.map (mapAttempt e)) (rotState a z) = rotState a (back l z) := by
  induction l with
  | nil => rw [List.map_nil, back_nil, back_nil]
  | cons x t ih =>
    rw [List.map_cons, back_cons, back_cons, ih]
    obtain ⟨j, _ | mark⟩ := x
    · rfl
    · exact symm_rot e a he j mark _

theorem undo_mapWord [Fintype J] [LinearOrder J] (g : Word rules (budget := budget))
    (z : State X Y n) : (mapWord e g).undo (rotState a z) = rotState a (g.undo z) := by
  rw [undo_eq_back, undo_eq_back, attempts_mapWord, back_map e a he]

theorem undo_mapCollection [Fintype J] [LinearOrder J] (γ : Collection rules budget)
    (z : State X Y n) :
    Collection.undo (mapCollection e γ) (rotState a z) =
      rotState a (Collection.undo γ z) := by
  unfold Collection.undo
  rw [memberList_mapCollection]
  generalize memberList γ = l
  induction l generalizing z with
  | nil => rfl
  | cons g t ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, undo_mapWord e a he]
    exact ih _

end Equivariant

section Measurable

theorem measurable_sigma {ι : Type*} {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] {f : ∀ i, α i → β i} (hf : ∀ i, Measurable (f i)) :
    Measurable (Sigma.map id f) := by
  intro s hs
  simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def] at hs ⊢
  exact fun i => hf i (hs i)

/-- The change of marks in all attempts of one shape. -/
def shapeEquiv (s : Shape J budget) :
    ((s.1 → ℝ) × Marks rules s) ≃ᵐ ((s.1 → ℝ) × Marks rules s) :=
  (MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piCongrRight fun i =>
      (MeasurableEquiv.refl Unit).sumCongr (e (s.2.2 i).1))

/-- The change of marks as a measurable equivalence of words. -/
def wordEquiv : Word rules (budget := budget) ≃ᵐ Word rules (budget := budget) where
  toFun := mapWord e
  invFun := mapWord fun j => (e j).symm
  left_inv := fun ⟨s, p⟩ =>
    congrArg (Sigma.mk (β := fun s => (s.1 → ℝ) × Marks rules s) s)
      ((shapeEquiv e s).symm_apply_apply p)
  right_inv := fun ⟨s, p⟩ =>
    congrArg (Sigma.mk (β := fun s => (s.1 → ℝ) × Marks rules s) s)
      ((shapeEquiv e s).apply_symm_apply p)
  measurable_toFun := measurable_sigma fun s => (shapeEquiv e s).measurable
  measurable_invFun := measurable_sigma fun s => (shapeEquiv e s).symm.measurable

/-- The change of marks as a measurable equivalence of collections. -/
def collectionEquiv : Collection rules budget ≃ᵐ Collection rules budget :=
  MeasurableEquiv.piCongrRight fun _ => (MeasurableEquiv.refl Unit).sumCongr (wordEquiv e)

theorem coe_collectionEquiv :
    ⇑(collectionEquiv (budget := budget) e) = mapCollection e := (rfl)

end Measurable

section Reference

variable [Fintype J] [LinearOrder J] (hfin : ∀ j, IsFiniteMeasure (rules j).reference)
  (he : ∀ j, MeasurePreserving (e j) (rules j).reference (rules j).reference)

omit [Fintype J] [LinearOrder J] in
include hfin in
theorem finite_markReference (s : Shape J budget) (i : Fin s.2.1.val) :
    IsFiniteMeasure (markReference (rules := rules) s i) := by
  have := hfin (s.2.2 i).1
  unfold markReference
  split <;> infer_instance

omit [Fintype J] [LinearOrder J] in
include hfin he in
theorem preserving_shape (s : Shape J budget) :
    MeasurePreserving (shapeEquiv e s)
      ((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := rules) s)))
      ((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := rules) s))) := by
  have := finite_markReference (rules := rules) hfin s
  have : IsFiniteMeasure priorityReference := by unfold priorityReference; infer_instance
  refine (MeasurePreserving.id _).prod (measurePreserving_pi _ _ fun i => ?_)
  refine ⟨((MeasurableEquiv.refl Unit).sumCongr (e (s.2.2 i).1)).measurable, ?_⟩
  change (markReference s i).map (Sum.map id (e (s.2.2 i).1)) = markReference s i
  have hm : Measurable (Sum.map (id : Unit → Unit) (e (s.2.2 i).1)) :=
    ((MeasurableEquiv.refl Unit).sumCongr (e (s.2.2 i).1)).measurable
  unfold markReference
  split
  · rw [Measure.map_map hm measurable_inr]
    conv_rhs => rw [← (he (s.2.2 i).1).map_eq, Measure.map_map measurable_inr (e _).measurable]
    rfl
  · rw [Measure.map_dirac' hm]
    rfl

omit [Fintype J] [LinearOrder J] in
include hfin he in
theorem preserving_word :
    MeasurePreserving (wordEquiv (budget := budget) e)
      (wordReference (rules := rules)) (wordReference (rules := rules)) := by
  refine ⟨(wordEquiv e).measurable, ?_⟩
  unfold wordReference
  rw [Measure.map_sum (wordEquiv e).measurable.aemeasurable]
  refine congrArg Measure.sum (funext fun s => ?_)
  have hmk : Measurable (fun p : (s.1 → ℝ) × Marks rules s =>
      (⟨s, p⟩ : Word rules (budget := budget))) := by
    intro t ht
    simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def] at ht
    exact ht s
  rw [Measure.map_map (wordEquiv e).measurable hmk]
  conv_rhs =>
    rw [← (preserving_shape e hfin he s).map_eq, Measure.map_map hmk (shapeEquiv e s).measurable]
  rfl

omit [LinearOrder J] in
include hfin in
theorem finite_wordReference :
    IsFiniteMeasure (wordReference (rules := rules) (budget := budget)) := by
  have : IsFiniteMeasure priorityReference := by unfold priorityReference; infer_instance
  have : ∀ s : Shape J budget, ∀ i, IsFiniteMeasure (markReference (rules := rules) s i) :=
    fun s => finite_markReference hfin s
  unfold wordReference
  rw [Measure.sum_fintype]
  infer_instance

include hfin he in
theorem preserving_history (cap : ℕ) :
    MeasurePreserving (wordEquiv (budget := budget) e)
      (historyReference (rules := rules) cap) (historyReference (rules := rules) cap) := by
  refine ⟨(wordEquiv e).measurable, ?_⟩
  have h : wordEquiv (budget := budget) e ⁻¹' {g | g.IsHistory cap} = {g | g.IsHistory cap} := by
    ext g
    exact isHistory_mapWord e cap g
  unfold historyReference
  conv_rhs => rw [← (preserving_word e hfin he).map_eq]
  rw [MeasurableEquiv.restrict_map, h]

include hfin he in
theorem preserving_collection (cap : ℕ) :
    MeasurePreserving (collectionEquiv (budget := budget) e)
      (collectionReference (rules := rules) cap) (collectionReference (rules := rules) cap) := by
  have := finite_wordReference (rules := rules) (budget := budget) hfin
  have : IsFiniteMeasure (historyReference (rules := rules) (budget := budget) cap) := by
    unfold historyReference; infer_instance
  have hfac : ∀ j : J, MeasurePreserving ((MeasurableEquiv.refl Unit).sumCongr (wordEquiv e))
      (Measure.dirac (Sum.inl ()) +
        ((historyReference (rules := rules) (budget := budget) cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr)
      (Measure.dirac (Sum.inl ()) +
        ((historyReference (rules := rules) (budget := budget) cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr) := by
    intro j
    set F := (MeasurableEquiv.refl Unit).sumCongr (wordEquiv (rules := rules) (budget := budget) e)
    refine ⟨F.measurable, ?_⟩
    have h : wordEquiv (budget := budget) e ⁻¹'
        {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} =
        {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := (rfl)
    have hr : (((historyReference (rules := rules) (budget := budget) cap).restrict
        {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map (wordEquiv e)) =
        (historyReference (rules := rules) cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
      conv_rhs => rw [← (preserving_history e hfin he cap).map_eq]
      rw [MeasurableEquiv.restrict_map, h]
    rw [Measure.map_add _ _ F.measurable, Measure.map_dirac' F.measurable,
      Measure.map_map F.measurable measurable_inr]
    congr 1
    conv_rhs => rw [← hr, Measure.map_map measurable_inr (wordEquiv e).measurable]
    rfl
  have hpi := measurePreserving_pi _ _ hfac
  refine ⟨(collectionEquiv e).measurable, ?_⟩
  have h : collectionEquiv (budget := budget) e ⁻¹' {γ | Collection.Valid cap γ} =
      {γ | Collection.Valid cap γ} := by
    ext γ
    exact valid_mapCollection e cap γ
  unfold collectionReference
  conv_rhs => rw [← hpi.map_eq]
  change Measure.map (collectionEquiv e) _ =
    (Measure.map (collectionEquiv e) _).restrict _
  rw [MeasurableEquiv.restrict_map, h]

end Reference

end

end SigmaModel.HistoryRotation
