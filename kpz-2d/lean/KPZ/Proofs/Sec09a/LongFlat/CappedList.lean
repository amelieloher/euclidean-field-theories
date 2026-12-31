module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Measurable lists with a deterministic size limit

The marking and truncation in Step 2 of the proof of Lemma 9.13. The bound on the exception is
an integral of the indicator of each marked square.
-/

public section

open MeasureTheory Set

namespace KPZ.LongFlat

variable {Ω α : Type*} [mΩ : MeasurableSpace Ω]

/-- All indices in the finite region whose mark is active. -/
noncomputable def markedList (S : Finset α) (B : α → Set Ω) (ω : Ω) : Finset α :=
  open Classical in
  S.filter fun z => ω ∈ B z

/-- Keep the marked list when it is below the cap and use the empty list otherwise. -/
noncomputable def cappedList (S : Finset α) (B : α → Set Ω) (cap : ℝ) (ω : Ω) : Finset α :=
  open Classical in
  let L := markedList S B ω
  if (L.card : ℝ) ≤ cap then L else ∅

omit mΩ in
theorem cappedListCard (S : Finset α) (B : α → Set Ω) {cap : ℝ} (hcap : 0 ≤ cap) (ω : Ω) :
    ((cappedList S B cap ω).card : ℝ) ≤ cap := by
  classical
  rw [cappedList]
  split
  · assumption
  · simpa only [Finset.card_empty, Nat.cast_zero] using hcap

omit mΩ in
theorem mem_cappedList (S : Finset α) (B : α → Set Ω) {cap : ℝ} {ω : Ω} {z : α}
    (hz : z ∈ S) (hB : ω ∈ B z) (hc : ((markedList S B ω).card : ℝ) ≤ cap) :
    z ∈ cappedList S B cap ω := by
  classical
  simp only [cappedList, hc, ↓reduceIte]
  exact Finset.mem_filter.2 ⟨hz, hB⟩

omit mΩ in
theorem measurable_markedList [Countable α] (S : Finset α)
    (B : α → Set Ω) (m : MeasurableSpace Ω) (hB : ∀ z, MeasurableSet[m] (B z)) :
    Measurable[m] (markedList S B) := by
  classical
  apply measurable_finset_iff.2
  intro z
  apply measurableSet_setOfPred.1
  by_cases hz : z ∈ S
  · simp only [markedList, Finset.mem_filter, hz, true_and]
    change MeasurableSet[m] (B z)
    exact hB z
  · simpa only [markedList, Finset.mem_filter, hz, false_and, ofPred_false] using @MeasurableSet.empty Ω m

/-- The truncated marked list is measurable for the same sigma-field as the marks. -/
theorem cappedListRegional [Countable α] (S : Finset α) (B : α → Set Ω) (cap : ℝ)
    {P : Measure Ω} (m : MeasurableSpace Ω) (hB : ∀ z, MeasurableSet[m] (B z)) :
    IsRandomFinsetIn P m (cappedList S B cap) := by
  classical
  have h := measurable_markedList S B m hB
  let truncate (L : Finset α) := if (L.card : ℝ) ≤ cap then L else ∅
  have ht : Measurable truncate := measurable_of_countable _
  have hm : Measurable[m] (cappedList S B cap) := ht.comp h
  intro F
  exact ⟨{ω | cappedList S B cap ω = F}, hm (measurableSet_singleton F), Filter.EventuallyEq.rfl⟩

/-- The probability that the marks exceed the cap, multiplied by the cap, is bounded by the
sum of the mark probabilities. -/
theorem cappedListException (S : Finset α) (B : α → Set Ω) {cap : ℝ} (hcap : 0 ≤ cap)
    {P : Measure Ω} [IsProbabilityMeasure P] (hB : ∀ z ∈ S, MeasurableSet (B z)) :
    cap * P.real {ω | cap < ((markedList S B ω).card : ℝ)} ≤
      ∑ z ∈ S, P.real (B z) := by
  classical
  let f (z : α) : Ω → ℝ := (B z).indicator 1
  have hf (z : α) (hz : z ∈ S) : Integrable (f z) P :=
    (integrable_const _).indicator (hB z hz)
  have he (ω : Ω) : ((markedList S B ω).card : ℝ) = ∑ z ∈ S, f z ω := by
    simp [f, markedList, Finset.sum_boole, Set.indicator_apply]
  have hsum : Integrable (fun ω => ∑ z ∈ S, f z ω) P := integrable_finsetSum _ hf
  have hcard : Integrable (fun ω => ((markedList S B ω).card : ℝ)) P :=
    hsum.congr (Filter.Eventually.of_forall fun ω => (he ω).symm)
  calc
    _ ≤ cap * P.real {ω | cap ≤ ((markedList S B ω).card : ℝ)} := by
      have hsub : {ω | cap < ((markedList S B ω).card : ℝ)} ⊆
          {ω | cap ≤ ((markedList S B ω).card : ℝ)} := fun ω hw => show
            cap ≤ ((markedList S B ω).card : ℝ) from (show cap < ((markedList S B ω).card : ℝ) from hw).le
      exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) hcap
    _ ≤ ∫ ω, ((markedList S B ω).card : ℝ) ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) hcard cap
    _ = _ := by
      simp_rw [he]
      rw [integral_finsetSum _ hf]
      exact Finset.sum_congr rfl fun z hz => by
        rw [show f z = (B z).indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator (hB z hz)]
        simp

end KPZ.LongFlat
