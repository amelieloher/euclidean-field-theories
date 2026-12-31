module

public import SigmaModel.Defs.Hist.Deletion
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# History coverage, P2:L2059, L2180 and L2187

A history's sites are determined by its finite shape. The first coverage moment
controls the probability that a local test reads an occupied slot.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryLocalAgreement

open Hist Compact
noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
/-- Functions of the discrete shape are measurable on the marked word space. -/
theorem measurable_shape {T : Type*} [MeasurableSpace T] (f : Shape J d.budget → T) :
    Measurable (fun g : d.Word => f g.1) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro a
  change MeasurableSet ((fun (_ : (a.1 → ℝ) × Marks d.rules a) => f a) ⁻¹' s)
  exact measurable_const hs

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList_iff (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  classical
  unfold memberList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by cases h : γ j <;> simp_all⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, by simp [hj]⟩
    simp [members, hj]

/-- The words forbidden when requiring absence on a set of sites. -/
@[expose] def meetingWords (A : Finset (Site R R)) : Set d.Word :=
  {g | (g.sites ∩ A).Nonempty}

/-- Collections with a word meeting a set of sites. -/
@[expose] def meeting (A : Finset (Site R R)) : Set d.Collection :=
  {γ | ∃ j, match γ j with
    | Sum.inl _ => False
    | Sum.inr g => g ∈ meetingWords d A}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
theorem measurableSet_meetingWords (A : Finset (Site R R)) :
    MeasurableSet (meetingWords d A) :=
  (measurable_shape d (fun s => ((s.1.biUnion fun j => (d.rules j).patch) ∩ A).Nonempty)).setOf

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurableSet_meeting (A : Finset (Site R R)) : MeasurableSet (meeting d A) := by
  apply Measurable.setOf
  apply Measurable.exists
  intro j
  have h : Measurable (Sum.elim (fun _ : Unit => False) (· ∈ meetingWords d A)) :=
    Measurable.sumElim measurable_const (measurableSet_meetingWords d A).mem
  have he : (fun γ : d.Collection => match γ j with
      | Sum.inl _ => False
      | Sum.inr g => g ∈ meetingWords d A) =
      Sum.elim (fun _ : Unit => False) (· ∈ meetingWords d A) ∘ (fun γ => γ j) := by
    funext γ
    cases he : γ j <;> simp only [Function.comp_apply, he, Sum.elim_inl, Sum.elim_inr]
  rw [he]
  exact h.comp (measurable_pi_apply j)

private def slotCount (x : Site R R) (a : Unit ⊕ d.Word) : ℝ :=
  match a with
  | Sum.inl _ => 0
  | Sum.inr g => if x ∈ g.sites then Real.exp (g.1.count + setDiameter g.sites) else 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
private theorem slotCount_nonneg (x : Site R R) (a : Unit ⊕ d.Word) :
    0 ≤ slotCount d x a := by
  cases a <;> simp [slotCount, apply_ite (fun t : ℝ => 0 ≤ t), Real.exp_nonneg]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
private theorem slotCount_bound (x : Site R R) (a : Unit ⊕ d.Word) :
    slotCount d x a ≤ Real.exp (d.budget + setDiameter (Finset.univ : Finset (Site R R))) := by
  classical
  rcases a with u | g
  · exact Real.exp_nonneg _
  simp only [slotCount]
  split
  · apply Real.exp_le_exp.mpr
    have hc : g.1.count ≤ d.budget := by
      unfold Shape.count
      exact (Finset.card_filter_le _ _).trans (by simpa using Nat.lt_succ_iff.mp g.1.2.1.isLt)
    have hd : setDiameter g.sites ≤ setDiameter (Finset.univ : Finset (Site R R)) := by
      unfold setDiameter
      exact (Finset.sup_mono (Finset.subset_univ _)).trans
        (Finset.sup_le fun y _ => (Finset.sup_mono (Finset.subset_univ _)).trans
          (Finset.le_sup (f := fun x => Finset.univ.sup (siteDist x)) (Finset.mem_univ y)))
    exact add_le_add (Nat.cast_le.mpr hc) (Nat.cast_le.mpr hd)
  · exact Real.exp_nonneg _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
private theorem measurable_slotCount (x : Site R R) : Measurable (slotCount d x) :=
  Measurable.sumElim measurable_const (measurable_shape d fun s =>
    let sites := s.1.biUnion fun j => (d.rules j).patch
    if x ∈ sites then Real.exp (s.count + setDiameter sites) else 0)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
private theorem integrable_slotCount {μ : Measure d.Collection} [IsFiniteMeasure μ]
    (x : Site R R) (j : J) : Integrable (fun γ => slotCount d x (γ j)) μ := by
  refine (integrable_const (Real.exp (d.budget +
    setDiameter (Finset.univ : Finset (Site R R))))).mono'
    ((measurable_slotCount d x).comp (measurable_pi_apply j)).aestronglyMeasurable ?_
  exact ae_of_all _ fun γ => by
    rw [Real.norm_of_nonneg (slotCount_nonneg d x _)]
    exact slotCount_bound d x _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moment_one_eq (E : Set d.Word) (r : State X Y n) (x : Site R R) :
    d.moment E r x 1 = ∫ γ, ∑ j : J, slotCount d x (γ j) ∂d.π E r := by
  unfold StepData.moment
  apply integral_congr_ae
  filter_upwards with γ
  simp only [one_mul, Real.rpow_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => (γ j).isRight)
    (fun j => slotCount d x (γ j))]
  have hz : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ (γ j).isRight),
      slotCount d x (γ j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    cases he : γ j <;> simp_all [slotCount]
  rw [hz, add_zero]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder J] [NeZero R] in
private theorem indicator_le_counts (A : Finset (Site R R)) (γ : d.Collection) :
    (meeting d A).indicator (fun _ => (1 : ℝ)) γ ≤
      ∑ x ∈ A, ∑ j : J, slotCount d x (γ j) := by
  classical
  by_cases h : γ ∈ meeting d A
  · rw [Set.indicator_of_mem h]
    obtain ⟨j, hj⟩ := h
    cases he : γ j with
    | inl u => simp [he] at hj
    | inr g =>
      have hg : (g.sites ∩ A).Nonempty := by simpa [he, meetingWords] using hj
      obtain ⟨x, hx⟩ := hg
      obtain ⟨hg, hA⟩ := Finset.mem_inter.mp hx
      calc
        1 ≤ slotCount d x (γ j) := by
          rw [he]
          simp only [slotCount, ite_eq_left hg]
          exact Real.one_le_exp (by positivity)
        _ ≤ ∑ k : J, slotCount d x (γ k) :=
          Finset.single_le_sum (fun k _ => slotCount_nonneg d x _) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum
          (f := fun y => ∑ k : J, slotCount d y (γ k))
          (fun y _ => Finset.sum_nonneg fun k _ => slotCount_nonneg d y _) hA
  · rw [Set.indicator_of_notMem h]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => slotCount_nonneg d x _

omit [DecidableEq X] [DecidableEq Y] in
theorem meeting_measure_le (E : Set d.Word) (r : State X Y n)
    [IsProbabilityMeasure (d.π E r)] (A : Finset (Site R R)) :
    (d.π E r).real (meeting d A) ≤ ∑ x ∈ A, d.moment E r x 1 := by
  rw [← mul_one ((d.π E r).real _), ← smul_eq_mul,
    ← integral_indicator_const 1 (measurableSet_meeting d A)]
  simp_rw [moment_one_eq d]
  rw [← integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun j _ => integrable_slotCount d x j))]
  refine integral_mono ((integrable_const _).indicator (measurableSet_meeting d A))
    (integrable_finsetSum _ (fun x _ =>
      integrable_finsetSum _ (fun j _ => integrable_slotCount d x j))) (indicator_le_counts d A)

omit [DecidableEq X] [DecidableEq Y] in
theorem local_mean_sub_empty_le (E : Set d.Word) (r : State X Y n)
    [IsProbabilityMeasure (d.π E r)] (A : Finset (Site R R))
    {F : d.Collection → ℂ} (hF : localTest d A F) (hbound : ∀ γ, ‖F γ‖ ≤ 1) :
    ‖(∫ γ, F γ ∂d.π E r) - F empty‖ ≤ 2 * ∑ x ∈ A, d.moment E r x 1 := by
  classical
  have hFi : Integrable F (d.π E r) :=
    (integrable_const (1 : ℝ)).mono' hF.1.aestronglyMeasurable (ae_of_all _ hbound)
  have hout (γ : d.Collection) (h : γ ∉ meeting d A) : F γ = F empty := by
    rw [hF.2 γ]
    congr 1
    funext j
    cases he : γ j with
    | inl u => cases u; simp [localRestriction, empty, he]
    | inr g =>
      have hn : ¬ (g.sites ∩ A).Nonempty := fun hm => h ⟨j, by simpa [he, meetingWords] using hm⟩
      simp [localRestriction, empty, he, hn]
  have hi : Integrable ((meeting d A).indicator fun _ => (2 : ℝ)) (d.π E r) :=
    (integrable_const _).indicator (measurableSet_meeting d A)
  have hb (γ : d.Collection) :
      ‖F γ - F empty‖ ≤ (meeting d A).indicator (fun _ => (2 : ℝ)) γ := by
    by_cases h : γ ∈ meeting d A
    · rw [Set.indicator_of_mem h]
      exact (norm_sub_le _ _).trans (by linarith [hbound γ, hbound empty])
    · simp [hout γ h, Set.indicator_of_notMem h]
  have hc : (∫ _ : d.Collection, F empty ∂d.π E r) = F empty := by simp
  rw [← hc, ← integral_sub hFi (integrable_const _)]
  calc
    _ ≤ ∫ γ, ‖F γ - F empty‖ ∂d.π E r := norm_integral_le_integral_norm _
    _ ≤ ∫ γ, (meeting d A).indicator (fun _ => (2 : ℝ)) γ ∂d.π E r :=
      integral_mono (hFi.sub (integrable_const _)).norm hi hb
    _ ≤ _ := by
      rw [integral_indicator_const _ (measurableSet_meeting d A), smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (meeting_measure_le d E r A) (by norm_num)

end
end SigmaModel.HistoryLocalAgreement
