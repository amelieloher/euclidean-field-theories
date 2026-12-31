module

public import SigmaModel.Proofs.Hist.Oscillation.Collections

/-!
# HistoryInverseOscillation: finite reference and measurable insertions
Fixed-volume integration for the generator difference, P2:L2061–2082.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryInverseOscillation

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

abbrev reference (d : StepData X Y (Site R R) J n) : Measure d.Word :=
  historyReference (rules := d.rules) (budget := d.budget) d.cap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem finite_reference (hd : ∀ j, IsFiniteMeasure (d.rules j).reference) :
    IsFiniteMeasure (reference d) := by
  classical
  let : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    infer_instance
  let (s : Shape J d.budget) (i : Fin s.2.1.val) :
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    unfold markReference
    split
    · let := hd (s.2.2 i).1
      exact Measure.isFiniteMeasure_map _ _
    · infer_instance
  let : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    rw [isFiniteMeasure_iff, wordReference, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro s _
    have : IsFiniteMeasure
        ((Measure.pi fun _ : s.1 => priorityReference).prod
          (Measure.pi (markReference (rules := d.rules) s))) := by infer_instance
    let := Measure.isFiniteMeasure_map
      ((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))) (fun w => (⟨s, w⟩ : d.Word))
    exact measure_lt_top _ _
  unfold reference historyReference
  infer_instance

omit [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_insert_word (γ : d.Collection) :
    Measurable (fun g : d.Word => Collection.insert γ g) := by
  classical
  intro U hU
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro s
  change MeasurableSet ((fun w => Collection.insert γ (Sigma.mk s w)) ⁻¹' U)
  by_cases hs : s.failures.Nonempty
  · have he (w : (s.1 → ℝ) × Marks d.rules s) :
        Collection.insert γ (Sigma.mk s w) =
          Function.update γ (s.failures.min' hs) (Sum.inr (Sigma.mk s w)) := by
      simp [Collection.insert, hs]
    simp only [he]
    have hm : Measurable (fun w : (s.1 → ℝ) × Marks d.rules s => (⟨s, w⟩ : d.Word)) :=
      fun _ h => (MeasurableSpace.measurableSet_iInf.mp h) s
    exact ((measurable_update γ).comp (measurable_inr.comp hm)) hU
  · have he (w : (s.1 → ℝ) × Marks d.rules s) :
        Collection.insert γ (Sigma.mk s w) = γ := by
      simp [Collection.insert, hs]
    simp only [he]
    exact measurable_const hU

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_cover_weight (A : Finset (Site R R)) (u : ℝ) :
    Measurable (coverWeight d A u) := by
  intro U hU
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro s
  change MeasurableSet ((fun _ : (s.1 → ℝ) × Marks d.rules s =>
    (∑ y ∈ s.1.biUnion (fun j => (d.rules j).patch),
      Real.exp (-u * setDistance {y} A))) ⁻¹' U)
  exact measurable_const (a := (∑ y ∈ s.1.biUnion (fun j => (d.rules j).patch),
    Real.exp (-u * setDistance {y} A))) hU

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_eq_zero_of_forbidden {γ : d.Collection} {g : d.Word}
    (hg : ¬ insertionAllowed d E r γ g) : d.rate E r γ g = 0 := by
  unfold StepData.rate
  exact ite_eq_right hg

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_pos_iff {γ : d.Collection} {g : d.Word} :
    0 < d.rate E r γ g ↔ insertionAllowed d E r γ g := by
  classical
  by_cases hg : insertionAllowed d E r γ g
  · have hr : d.rate E r γ g = d.localWeight g r *
        Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) := by
      unfold StepData.rate
      exact ite_eq_left hg
    exact iff_of_true (hr.symm ▸ mul_pos hg.2.2.2.1 (Real.exp_pos _)) hg
  · simp [rate_eq_zero_of_forbidden hg, hg]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem delta_of_allowed {γ : d.Collection} {g : d.Word} (G : d.Collection → ℂ)
    (hg : insertionAllowed d E r γ g) : d.delta E r G γ g = G (Collection.insert γ g) - G γ := by
  unfold StepData.delta
  exact ite_eq_left hg

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem delta_of_forbidden {γ : d.Collection} {g : d.Word} (G : d.Collection → ℂ)
    (hg : ¬ insertionAllowed d E r γ g) : d.delta E r G γ g = 0 := by
  unfold StepData.delta
  exact ite_eq_right hg

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_delta {G : d.Collection → ℂ} (hG : Measurable G)
    (γ : d.Collection) (hr : Measurable (d.rate E r γ)) :
    Measurable (d.delta E r G γ) := by
  classical
  have ha : MeasurableSet {g : d.Word | insertionAllowed d E r γ g} := by
    simpa only [Set.preimage, Set.mem_Ioi, rate_pos_iff] using
      hr (t := Set.Ioi 0) measurableSet_Ioi
  unfold StepData.delta
  exact ((hG.comp (measurable_insert_word γ)).sub measurable_const).ite ha measurable_const

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem norm_delta_le {G : d.Collection → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hG : ∀ γ, ‖G γ‖ ≤ M) (γ : d.Collection) (g : d.Word) :
    ‖d.delta E r G γ g‖ ≤ 2 * M := by
  classical
  by_cases hg : insertionAllowed d E r γ g
  · rw [delta_of_allowed G hg]
    exact (norm_sub_le _ _).trans (by linarith [hG (Collection.insert γ g), hG γ])
  · simpa [delta_of_forbidden G hg] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM

/-- Fixed-volume facts needed to integrate the generator identity. -/
structure RateBounds (E : Set d.Word) (r : State X Y n) : Prop where
  nonneg : ∀ γ g, 0 ≤ d.rate E r γ g
  le_one : ∀ γ g, d.rate E r γ g ≤ 1
  measurable : Measurable (fun z : d.Collection × d.Word => d.rate E r z.1 z.2)

namespace RateBounds

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem section_measurable (hr : RateBounds (d := d) E r) (γ : d.Collection) :
    Measurable (d.rate E r γ) :=
  hr.measurable.comp (measurable_const.prodMk measurable_id)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem integrable_rate (hr : RateBounds (d := d) E r) [IsFiniteMeasure (reference d)]
    (γ : d.Collection) : Integrable (d.rate E r γ) (reference d) :=
  Integrable.of_bound (hr.section_measurable γ).aestronglyMeasurable 1
    (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (hr.nonneg γ g)]; exact hr.le_one γ g)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem integrable_mul {f : d.Word → ℂ} (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (γ : d.Collection) (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ g, ‖f g‖ ≤ M) :
    Integrable (fun g => (d.rate E r γ g : ℂ) * f g) (reference d) := by
  have hm := (Complex.continuous_ofReal.measurable.comp (hr.section_measurable γ)).mul hf
  refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun g => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.nonneg γ g)]
  exact (mul_le_mul_of_nonneg_left (hb g) (hr.nonneg γ g)).trans
    (by simpa using mul_le_mul_of_nonneg_right (hr.le_one γ g) hM)

end RateBounds
end
end SigmaModel.HistoryInverseOscillation

