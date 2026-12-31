module

public import SigmaModel.Proofs.Hist.Symmetry.Words
public import Mathlib.Probability.Independence.Basic
public import SigmaModel.Proofs.Hist.Normalisation.Words

/-! # HistorySymmetry: the marked word law and null priority ties (P2:L1785, L1837, L1864). -/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

abbrev WordFibre (d : StepData X Y (Site R R) J n) (t : Shape J d.budget) :=
  (t.1 → ℝ) × Marks d.rules t

instance : IsProbabilityMeasure priorityReference := by
  refine ⟨?_⟩
  rw [priorityReference, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

omit [DecidableEq X] [DecidableEq Y] in
private theorem isProbabilityMeasure_markReference {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (t : Shape J d.budget) (i : Fin t.2.1.val) :
    IsProbabilityMeasure (markReference (rules := d.rules) t i) := by
  have := (hp.normalized (t.2.2 i).1).1
  unfold markReference
  split
  · exact ⟨by rw [Measure.map_apply measurable_inr MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · infer_instance

private def wordFibreMeasure (t : Shape J d.budget) : Measure (WordFibre d t) :=
  (Measure.pi fun _ : t.1 => priorityReference).prod
    (Measure.pi (markReference (rules := d.rules) t))

omit [DecidableEq X] [DecidableEq Y] in
private theorem isProbabilityMeasure_wordFibre {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (t : Shape J d.budget) :
    IsProbabilityMeasure (wordFibreMeasure (d := d) t) := by
  let _ (i : Fin t.2.1.val) := isProbabilityMeasure_markReference hp t i
  unfold wordFibreMeasure
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem wordReference_finite {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties d C P c₀ cPath) :
    IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
  classical
  refine ⟨?_⟩
  unfold wordReference
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro t _
  have := isProbabilityMeasure_wordFibre hp t
  change ((wordFibreMeasure (d := d) t).map (Sigma.mk t)) Set.univ < ∞
  rw [Measure.map_apply (measurable_sigma_mk _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]
  exact ENNReal.one_lt_top

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem markReference_preserving (hs : s.Valid d) (t : Shape J d.budget)
    (i : Fin t.2.1.val) :
    MeasurePreserving ((MeasurableEquiv.refl Unit).sumCongr (s.mark (t.2.2 i).1))
      (markReference (rules := d.rules) t i)
      (markReference (rules := d.rules) (shapeEquiv s.label t) i) := by
  let e := (MeasurableEquiv.refl Unit).sumCongr (s.mark (t.2.2 i).1)
  refine ⟨e.measurable, ?_⟩
  change Measure.map e
      (if (t.2.2 i).2 then (d.rules (t.2.2 i).1).reference.map Sum.inr
        else Measure.dirac (Sum.inl ())) =
    if (t.2.2 i).2 then (d.rules (s.label (t.2.2 i).1)).reference.map Sum.inr
        else Measure.dirac (Sum.inl ())
  split
  · rw [Measure.map_map e.measurable measurable_inr,
      show (e ∘ Sum.inr) = Sum.inr ∘ s.mark (t.2.2 i).1 from rfl,
      ← Measure.map_map measurable_inr (s.mark (t.2.2 i).1).measurable,
      (hs.2.2.1 (t.2.2 i).1).2.2.map_eq]
  · rw [Measure.map_dirac' e.measurable]
    rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem wordReference_preserving {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d) :
    MeasurePreserving (wordEquiv s) (wordReference (rules := d.rules) (budget := d.budget))
      wordReference := by
  refine ⟨(wordEquiv s).measurable, ?_⟩
  change Measure.map (wordEquiv s) (Measure.sum fun t : Shape J d.budget =>
      (wordFibreMeasure t).map (Sigma.mk t)) = _
  rw [Measure.map_sum (wordEquiv s).measurable.aemeasurable]
  have hcomp (t : Shape J d.budget) :
      ((wordFibreMeasure t).map (Sigma.mk t)).map (wordEquiv s) =
        (wordFibreMeasure (shapeEquiv s.label t)).map (Sigma.mk (shapeEquiv s.label t)) := by
    let _ (i : Fin t.2.1.val) : SigmaFinite (markReference (rules := d.rules) t i) := by
      have := isProbabilityMeasure_markReference hp t i
      infer_instance
    let _ (i : Fin (shapeEquiv s.label t).2.1.val) :
        SigmaFinite (markReference (rules := d.rules) (shapeEquiv s.label t) i) := by
      have := isProbabilityMeasure_markReference hp (shapeEquiv s.label t) i
      infer_instance
    have hν (i : Fin t.2.1.val) :
        SigmaFinite (markReference (rules := d.rules) (shapeEquiv s.label t) i) := by
      have := isProbabilityMeasure_markReference hp (shapeEquiv s.label t) i
      infer_instance
    have hm := measurePreserving_pi _ _ (hν := hν) (markReference_preserving s hs t)
    have hF : MeasurePreserving (wordFibreEquiv s t) (wordFibreMeasure t)
        (wordFibreMeasure (shapeEquiv s.label t)) :=
      (measurePreserving_piCongrLeft (fun _ => priorityReference)
        (t.1.equivMap s.label.toEmbedding)).prod hm
    rw [Measure.map_map (wordEquiv s).measurable (measurable_sigma_mk _)]
    have he : (wordEquiv s ∘ Sigma.mk t) =
        Sigma.mk (shapeEquiv s.label t) ∘ wordFibreEquiv s t := rfl
    rw [he, ← Measure.map_map (measurable_sigma_mk _) (wordFibreEquiv s t).measurable]
    rw [hF.map_eq]
  simp_rw [hcomp]
  exact Measure.sum_comp_equiv (shapeEquiv s.label) (fun t : Shape J d.budget =>
    (wordFibreMeasure t).map (Sigma.mk t))

private theorem ae_injective_priorities {I : Type*} [Fintype I] :
    ∀ᵐ f : I → ℝ ∂Measure.pi (fun _ : I => priorityReference), Function.Injective f := by
  classical
  let μ := Measure.pi fun _ : I => priorityReference
  have he (i : I) := measurePreserving_eval (fun _ : I => priorityReference) i
  have hi := iIndepFun_pi (μ := fun _ : I => priorityReference) (X := fun _ => id)
    (fun _ => aemeasurable_id)
  rw [show (fun f : I → ℝ => Function.Injective f) =
    (fun f => ∀ i j, i ≠ j → f i ≠ f j) by
      funext f
      exact propext ⟨fun h _ _ hn he => hn (h he), fun h i j he => by
        by_contra hn
        exact h i j hn he⟩]
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => False.elim (h hij)
  have hmap : μ.map (fun f : I → ℝ => (f i, f j)) =
      priorityReference.prod priorityReference := by
    rw [(hi.indepFun hij).map_prod_eq_prod_map_map (he i).aemeasurable (he j).aemeasurable,
      (he i).map_eq, (he j).map_eq]
  have hnull : NullSingletonClass priorityReference := by unfold priorityReference; infer_instance
  have hne : ∀ᵐ v ∂priorityReference.prod priorityReference, v.1 ≠ v.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
      (Filter.Eventually.of_forall fun x => (priorityReference.ae_ne x).mono fun _ h => h.symm)
  rw [← hmap] at hne
  have hae := (ae_map_iff ((he i).measurable.prodMk (he j).measurable).aemeasurable
    ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mp hne
  exact hae.mono fun f hf _ => hf

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_wordReference_injective {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) :
    ∀ᵐ g : d.Word ∂wordReference, Function.Injective g.2.1 := by
  classical
  change ∀ᵐ g : d.Word ∂Measure.sum (fun t : Shape J d.budget =>
    (wordFibreMeasure t).map (Sigma.mk t)), Function.Injective g.2.1
  have hm : MeasurableSet {g : d.Word | Function.Injective g.2.1} := by
    apply Measurable.setOf
    apply measurable_from_sigma
    intro t
    change Measurable (fun v : WordFibre d t => ∀ i j : t.1, v.1 i = v.1 j → i = j)
    exact Measurable.forall fun i => Measurable.forall fun j =>
      (((measurable_pi_apply i).comp measurable_fst).eq
        ((measurable_pi_apply j).comp measurable_fst)).imp measurable_const
  refine Measure.ae_sum_iff.mpr fun t => (ae_map_iff (measurable_sigma_mk t).aemeasurable hm).mpr ?_
  let _ (i : Fin t.2.1.val) : IsProbabilityMeasure (markReference (rules := d.rules) t i) :=
    isProbabilityMeasure_markReference hp t i
  change ∀ᵐ p ∂(Measure.pi fun _ : t.1 => priorityReference).prod
    (Measure.pi (markReference (rules := d.rules) t)), Function.Injective p.1
  exact Measure.quasiMeasurePreserving_fst.ae ae_injective_priorities

omit [DecidableEq X] [DecidableEq Y] in
theorem historyReference_preserving {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d) :
    MeasurePreserving (wordEquiv s) (historyReference (rules := d.rules)
      (budget := d.budget) d.cap) (historyReference d.cap) := by
  have h := (wordReference_preserving s hp hs).restrict_preimage
    (HistoryNormalisation.measurableSet_isHistory d.cap)
  have he : (wordEquiv s ⁻¹' {g : d.Word | g.IsHistory d.cap}) =ᵐ[wordReference]
      {g : d.Word | g.IsHistory d.cap} := by
    filter_upwards [ae_wordReference_injective hp] with g hg
    exact propext (isHistory_relabel s hs g hg)
  rw [Measure.restrict_congr_set he] at h
  exact h

end

end SigmaModel.HistorySymmetry




