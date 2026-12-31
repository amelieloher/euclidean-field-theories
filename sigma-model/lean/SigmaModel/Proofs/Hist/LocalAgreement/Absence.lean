module

public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
public import SigmaModel.Proofs.Hist.LocalAgreement.DensityComparison
public import SigmaModel.Defs.Hist.Hypotheses

/-!
# Absence probabilities, P2:L2182–2187

Forbidding words meeting a site multiplies the partition function by the
probability of absence at that site.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryLogIncrement

open Compact Hist HistoryLocalAgreement
noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

@[expose] def absence (A : Finset (Site R R)) (γ : d.Collection) : ℝ :=
  (meeting d A)ᶜ.indicator (fun _ => 1) γ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
theorem absence_bound (A : Finset (Site R R)) (γ : d.Collection) : |absence d A γ| ≤ 1 := by
  by_cases h : γ ∈ (meeting d A)ᶜ
  · simp [absence, Set.indicator_of_mem h]
  · simp [absence, Set.indicator_of_notMem h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurable_absence (A : Finset (Site R R)) : Measurable (absence d A) :=
  measurable_const.indicator (measurableSet_meeting d A).compl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder J] [NeZero R] in
theorem localTest_absence (A : Finset (Site R R)) :
    localTest d A (fun γ => (absence d A γ : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (measurable_absence d A), fun γ => ?_⟩
  have he : γ ∈ meeting d A ↔ localRestriction d A γ ∈ meeting d A := by
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · cases h : γ j with
      | inl u => simp [h] at hj
      | inr g =>
        have hg : (g.sites ∩ A).Nonempty := by simpa [h, meetingWords] using hj
        simp [localRestriction, h, hg, meetingWords]
    · cases h : γ j with
      | inl u => simp [localRestriction, h] at hj
      | inr g =>
        by_cases hg : (g.sites ∩ A).Nonempty
        · simpa [h, meetingWords] using hg
        · simp [localRestriction, h, hg] at hj
  by_cases h : γ ∈ meeting d A
  · simp [absence, Set.indicator_of_notMem, h, he.mp h]
  · have h' : localRestriction d A γ ∉ meeting d A := fun hm => h (he.mpr hm)
    simp [absence, Set.indicator_of_mem, h, h']

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mean_absence (E : Set d.Word) (r : State X Y n)
    [IsProbabilityMeasure (d.π E r)] (A : Finset (Site R R)) :
    (∫ γ, absence d A γ ∂d.π E r) = 1 - (d.π E r).real (meeting d A) := by
  simp only [absence, integral_indicator_const _ (measurableSet_meeting d A).compl,
    smul_eq_mul, mul_one]
  simpa using measureReal_compl (μ := d.π E r) (measurableSet_meeting d A)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem weight_forbid (E : Set d.Word) (r : State X Y n)
    (A : Finset (Site R R)) (γ : d.Collection) :
    d.weight (E ∪ meetingWords d A) r γ = absence d A γ * d.weight E r γ := by
  classical
  have h : d.active (E ∪ meetingWords d A) r γ ↔
      d.active E r γ ∧ γ ∉ meeting d A := by
    have hm : γ ∈ meeting d A ↔ ∃ g ∈ memberList γ, g ∈ meetingWords d A := by
      constructor
      · rintro ⟨j, hj⟩
        cases he : γ j with
        | inl u => simp [he] at hj
        | inr g => exact ⟨g, (mem_memberList_iff d γ g).mpr ⟨j, he⟩, by simpa [he] using hj⟩
      · rintro ⟨g, hg, ha⟩
        obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).mp hg
        exact ⟨j, by simpa [hj]⟩
    simp only [hm, StepData.active, Set.mem_union, not_or, not_exists]
    grind
  by_cases ha : γ ∈ meeting d A
  · have hn : ¬ d.active (E ∪ meetingWords d A) r γ := fun hc => (h.mp hc).2 ha
    simp [StepData.weight, hn, absence, Set.indicator_of_notMem, ha]
  · have he : d.active (E ∪ meetingWords d A) r γ ↔ d.active E r γ := h.trans (by simp [ha])
    simp [StepData.weight, he, absence, Set.indicator_of_mem, ha]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem absence_eq_div (E : Set d.Word) (r : State X Y n) (A : Finset (Site R R))
    (hm : Measurable (d.weight E r)) (hn : ∀ γ, 0 ≤ d.weight E r γ) (hZ : 0 < d.Z E r) :
    (∫ γ, absence d A γ ∂d.π E r) = d.Z (E ∪ meetingWords d A) r / d.Z E r := by
  rw [StepData.π, HistoryWeights.law]
  have hweight : (d.weights E).weight r = d.weight E r := by simp only [StepData.weights]
  have hz : (d.weights E).Z r = d.Z E r := by rw [StepData.Z]
  rw [hweight, hz]
  rw [integral_realDensity (w := fun γ => d.weight E r γ / d.Z E r)
    (hm.div_const _) (fun γ => div_nonneg (hn γ) hZ.le)]
  simp only [StepData.Z, StepData.weights, HistoryWeights.Z]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with γ
  rw [weight_forbid d E r A γ, smul_eq_mul]
  ring

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
theorem meetingWords_insert (S : Finset (Site R R)) (x : Site R R) :
    meetingWords d (insert x S) = meetingWords d S ∪ meetingWords d {x} := by
  ext g
  simp only [meetingWords, Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter,
    Finset.mem_insert, Set.mem_union, Finset.mem_singleton]
  grind

omit [DecidableEq X] [DecidableEq Y] in
theorem partition_full_eq (E : Set d.Word) (r r' : State X Y n)
    (hr : r ∈ d.chart) (hr' : r' ∈ d.chart)
    {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath) :
    d.Z (E ∪ meetingWords d Finset.univ) r = d.Z (E ∪ meetingWords d Finset.univ) r' := by
  classical
  have hemp (u : State X Y n) (hu : u ∈ d.chart) (γ : d.Collection) :
      d.active (E ∪ meetingWords d Finset.univ) u γ ↔ γ = empty := by
    constructor
    · intro h
      funext j
      cases hj : γ j with
      | inl a => cases a; rfl
      | inr g =>
        obtain ⟨k, hk⟩ := (h.2.1.1 j g hj).1.2.1.1
        have hhist := (h.2.1.1 j g hj).1
        have hk' : k ∈ g.1.1 := by
          rw [hhist.2.2.1]
          exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_self _ _⟩
        obtain ⟨x, hx⟩ := (hd.moving k).1
        have hs : x ∈ g.sites := Finset.mem_biUnion.mpr ⟨k, hk', (hd.locality k).1 hx⟩
        exact False.elim ((h.2.2 g ((mem_memberList_iff d γ g).mpr ⟨j, hj⟩)).1
          (Or.inr ⟨x, Finset.mem_inter.mpr ⟨hs, Finset.mem_univ _⟩⟩))
    · rintro rfl
      refine ⟨hu, ⟨?_, ?_⟩, ?_⟩
      · simp [empty]
      · simp [empty]
      · simp [memberList, members, empty]
  simp only [StepData.Z, HistoryWeights.Z, StepData.weights]
  apply integral_congr_ae
  filter_upwards with γ
  unfold StepData.weight
  rw [propext (hemp r hr γ), propext (hemp r' hr' γ)]
  split
  · rename_i h
    subst γ
    simp [StepData.exponent, Collection.undo, memberList, members, empty]
  · rfl

end
end SigmaModel.HistoryLogIncrement
