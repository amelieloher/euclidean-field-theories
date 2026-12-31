module

public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Proofs.Hist.SelectedMarks.Words

/-!
# u.hist.prefixmeasure (P2:L1947): `HistorySelectedMarks.Stmt`

The requested attempt indices are fixed before any mark is drawn. For a fixed input, shape and
priorities, the marks are integrated in chronological order: a requested attempt is forced to
fail, costs at most `C` and keeps its mark under the reference law; every other attempt has
total mass at most one. The paper states this as "we integrate prescribed failure marks against
their product law ... we lose at most `C^t`"; the bound holds for every imposed success list.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

theorem isProbability_priority : IsProbabilityMeasure priorityReference := by
  refine ⟨?_⟩
  rw [priorityReference, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The bound for a fixed input field, summed over all words. -/
theorem lintegral_words_le (C : ℝ) (hC : 1 ≤ C) (hd : ∀ j, (d.rules j).Normalized)
    (hfail : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C) (F : Finset (J × ℕ)) {t : ℕ}
    (q : Request (J := J) t) (hq : Function.Injective q) (r : State X Y n)
    (S : (Fin t → TaggedMark d) → ℝ≥0∞) (hS : Measurable S) (H : d.Word → ℝ≥0∞)
    (hout : ∀ g ∉ complete d, H g = 0) (hreq : ∀ g, ¬ d.requested q g → H g = 0)
    (hle : ∀ g ∈ complete d, d.requested q g →
      H g ≤ ENNReal.ofReal (d.forwardDensity F r g) * S (fun i => d.readRequest (q i) g)) :
    ∫⁻ g, H g ∂wordReference ≤ ENNReal.ofReal (C ^ t) * ∫⁻ y, S y ∂Measure.pi (nu d q) := by
  by_cases h0 : ∀ i, 0 < (q i).2
  swap
  · have hH : ∀ g, H g = 0 := by
      refine fun g => hreq g fun h => h0 fun i => ?_
      obtain ⟨k, hk, -⟩ := h i
      rw [← hk]
      exact Nat.succ_pos _
    simp [hH]
  have := isProbability_priority
  have := fun i => isProbability_nu d hd q i
  have hmref := isProbability_mref d hd
  set y0 : Fin t → TaggedMark d := fun i => ⟨(q i).1, Sum.inl ()⟩ with hy0
  have hrest : rest q 0 = Finset.univ := Finset.filter_true_of_mem fun i _ => h0 i
  have hbound : bound d C q S 0 y0 =
      ENNReal.ofReal (C ^ t) * ∫⁻ y, S y ∂Measure.pi (nu d q) := by
    rw [bound, hrest, Finset.card_univ, Fintype.card_fin, lmarginal_univ,
      ENNReal.ofReal_pow (zero_le_one.trans hC)]
  rw [← hbound]
  -- The sum over shapes.
  have hshape : ∫⁻ g, H g ∂wordReference = ∑ s : Shape J d.budget,
      ∫⁻ u, H ⟨s, u⟩ ∂((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))) := by
    unfold wordReference
    rw [lintegral_sum_measure, tsum_fintype]
    exact Finset.sum_congr rfl fun s _ =>
      (MovesMixture.measurableEmbedding_sigmaMk
        (α := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s) s).lintegral_map _
  rw [hshape, Fintype.sum_prod_type, Finset.sum_eq_single (Finset.univ : Finset J)]
  rotate_left
  · intro A _ hA
    refine Finset.sum_eq_zero fun w _ => ?_
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    exact hout _ fun h => hA h.2
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.sum_sigma]
  -- One shape: integrate the marks first, then the priorities.
  let prio : (↥(Finset.univ : Finset J) → ℝ) → J → ℝ :=
    fun p j => if h : j ∈ (Finset.univ : Finset J) then p ⟨j, h⟩ else 0
  let prioLaw : Measure (↥(Finset.univ : Finset J) → ℝ) :=
    Measure.pi fun _ => priorityReference
  have hone : ∀ (m : Fin (d.budget + 1)) (s : Fin m.val → J × Bool),
      ∫⁻ u, H ⟨(Finset.univ, ⟨m, s⟩), u⟩ ∂(prioLaw.prod
          (Measure.pi fun i => mref d (s i))) ≤
        ∫⁻ p, tree d F q (prio p) S r Finset.univ 0 y0 (List.ofFn s) ∂prioLaw := by
    intro m s
    have := fun i => hmref (s i)
    have hpt : ∀ u : (↥(Finset.univ : Finset J) → ℝ) ×
        ((i : Fin m.val) → Unit ⊕ (d.rules (s i).1).Mark),
        H ⟨(Finset.univ, ⟨m, s⟩), u⟩ ≤ tail d F q (prio u.1) S r Finset.univ 0 y0
          (List.ofFn fun i => att d (s i).1 (u.2 i)) := by
      intro u
      set g : d.Word := ⟨(Finset.univ, ⟨m, s⟩), u⟩ with hg
      by_cases hc : g ∈ complete d
      swap
      · rw [hout g hc]
        exact zero_le
      by_cases hr : d.requested q g
      swap
      · rw [hreq g hr]
        exact zero_le
      exact (hle g hc hr).trans_eq (forwardDensity_mul_eq_tail d hd F q S r g hc hr)
    refine (lintegral_mono hpt).trans ((lintegral_prod_le _).trans_eq ?_)
    exact lintegral_congr fun p =>
      lintegral_tail d hd F q (prio p) S hS s r Finset.univ 0 y0
  refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s _ => hone m s).trans ?_
  refine (Finset.sum_le_sum fun m _ => sum_lintegral_le _ _ _).trans
    ((sum_lintegral_le _ _ _).trans ?_)
  refine (lintegral_mono (g := fun _ => bound d C q S 0 y0) fun p => ?_).trans_eq ?_
  · rw [Fin.sum_univ_eq_sum_range (fun m => ∑ s : Fin m → J × Bool,
      tree d F q (prio p) S r Finset.univ 0 y0 (List.ofFn s))]
    exact sum_tree_le d C F q (prio p) S hd hfail hq hS _ _ _ _ _
  · rw [lintegral_const, measure_univ, mul_one]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The statement u.hist.prefixmeasure for one step. -/
theorem requestLaw_le (C : ℝ) (hC : 1 ≤ C) (hd : ∀ j, (d.rules j).Normalized)
    (hfail : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C) (F : Finset (J × ℕ)) {t : ℕ}
    (q : Request (J := J) t) (hq : Function.Injective q) :
    d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)) := by
  have := isProbability_priority
  have := fun i => isProbability_nu d hd q i
  have hmark : ∀ s : Shape J d.budget, ∀ i,
      IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    fun s i => isProbability_mref d hd (s.2.2 i)
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    infer_instance
  have : SFinite d.input := by
    unfold StepData.input SigmaModel.normalize StepData.area
    infer_instance
  have href : d.requestReference q = Measure.pi (nu d q) := rfl
  refine Measure.le_iff.2 fun s hs => ?_
  have hread := measurable_read d q
  have hreq := measurableSet_requested d q
  set E : Set (State X Y n × d.Word) :=
    (fun z => (z.1, fun i => d.readRequest (q i) z.2)) ⁻¹' s ∩ {z | d.requested q z.2} with hE
  have hEm : MeasurableSet E := (hread hs).inter hreq
  set f : State X Y n × d.Word → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (d.forwardDensity F z.1 z.2) with hf
  have hfm : Measurable f := measurable_forwardDensity d hd F
  have hlhs : d.requestLaw F q s =
      ∫⁻ r, ∫⁻ g, E.indicator f (r, g) ∂(wordReference.restrict (complete d)) ∂d.input := by
    unfold StepData.requestLaw
    rw [Measure.map_apply hread hs, Measure.restrict_apply (hread hs)]
    change ((d.input.prod (wordReference.restrict (complete d))).withDensity f) E = _
    rw [withDensity_apply _ hEm, ← lintegral_indicator hEm,
      lintegral_prod _ (hfm.indicator hEm).aemeasurable]
  rw [hlhs, Measure.smul_apply, smul_eq_mul, href, Measure.prod_apply hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r => ?_
  have hsec : MeasurableSet (Prod.mk r ⁻¹' s) := measurable_prodMk_left hs
  set S : (Fin t → TaggedMark d) → ℝ≥0∞ := (Prod.mk r ⁻¹' s).indicator 1 with hS
  have hSm : Measurable S := measurable_const.indicator hsec
  rw [← lintegral_indicator (measurableSet_complete d), ← lintegral_indicator_one hsec]
  refine lintegral_words_le d C hC hd hfail F q hq r S hSm _ (fun g hg => ?_)
    (fun g hg => ?_) (fun g hg hr => ?_)
  · exact Set.indicator_of_notMem hg _
  · refine Set.indicator_apply_eq_zero.2 fun _ => ?_
    exact Set.indicator_of_notMem (fun h : (r, g) ∈ E => hg h.2) _
  · rw [Set.indicator_of_mem hg]
    by_cases h : (r, g) ∈ E
    · rw [Set.indicator_of_mem h]
      have h1 : S (fun i => d.readRequest (q i) g) = 1 :=
        Set.indicator_of_mem (show _ ∈ Prod.mk r ⁻¹' s from h.1) _
      rw [h1, mul_one]
    · rw [Set.indicator_of_notMem h]
      exact zero_le

end SigmaModel.HistorySelectedMarks

namespace SigmaModel

/-- u.hist.prefixmeasure (P2:L1947): measurability of the request event and of the recorded
marks, and the `C ^ t` domination of the requested law. -/
theorem HistorySelectedMarks.proof : HistorySelectedMarks.Stmt := by
  intro n _ C P c₀ cPath hC _ _ R _ _ X Y J _ _ _ _ _ _ d hp _ t F q hq
  exact ⟨HistorySelectedMarks.measurableSet_requested d q,
    HistorySelectedMarks.measurable_read d q,
    HistorySelectedMarks.requestLaw_le d C hC hp.normalized hp.failBound F q hq⟩

end SigmaModel
