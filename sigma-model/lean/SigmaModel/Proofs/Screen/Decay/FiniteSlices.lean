module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Finite selection-slice cancellation for ScreenDecayAtGrid, L6171–L6177. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenDecay

/-- A bounded test whose sums over the excluded slices vanish is bounded by the
probability of the retained slices. -/
theorem finite_slice_bound {Ω L I : Type*} [MeasurableSpace Ω] [Fintype L] [Nonempty L]
    [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hf₁ : ∀ q, |f q| ≤ 1)
    (sel : L → Ω → I) (P : I → Prop)
    (hm : ∀ g j, MeasurableSet {q | sel g q = j})
    (hc : ∀ j, ¬ P j → ∑ g, ∫ q in {q | sel g q = j}, f q ∂μ = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ g, μ {q | P (sel g q)} ≤ ENNReal.ofReal B) :
    |∫ q, f q ∂μ| ≤ B := by
  classical
  let E (g : L) (j : I) : Set Ω := {q | sel g q = j}
  let A (g : L) : Set Ω := {q | P (sel g q)}
  have hfint : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hf₁ q)
  have hA (g : L) : MeasurableSet (A g) := by
    have he : A g = ⋃ j : {j : I // P j}, E g j.val := by
      ext q
      simp only [A, E, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun h => ⟨sel g q, h, rfl⟩, fun ⟨j, hj, he⟩ => he ▸ hj⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => hm g j
  have hsum (g : L) (s : Finset I) (q : Ω) :
      (∑ j ∈ s, (E g j).indicator f q) = if sel g q ∈ s then f q else 0 := by
    by_cases h : sel g q ∈ s
    · rw [ite_eq_left h, Finset.sum_eq_single (sel g q)]
      · simp [E]
      · intro j _ hj
        exact Set.indicator_of_notMem (show q ∉ E g j from Ne.symm hj) f
      · exact fun h' => (h' h).elim
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro j hj
      exact Set.indicator_of_notMem (show q ∉ E g j from fun he =>
        h (by simpa only [show sel g q = j from he] using hj)) f
  have hpartition (g : L) (s : Finset I) :
      (∑ j ∈ s, ∫ q in E g j, f q ∂μ) =
        ∫ q, if sel g q ∈ s then f q else 0 ∂μ := by
    calc
      _ = ∑ j ∈ s, ∫ q, (E g j).indicator f q ∂μ := by
        exact Finset.sum_congr rfl fun j _ => (integral_indicator (hm g j)).symm
      _ = _ := by
        rw [← integral_finsetSum s (fun j _ => hfint.indicator (hm g j))]
        exact integral_congr_ae (Filter.Eventually.of_forall (hsum g s))
  have hall (g : L) : (∑ j, ∫ q in E g j, f q ∂μ) = ∫ q, f q ∂μ := by
    simpa using hpartition g Finset.univ
  have hgood (g : L) : (∑ j ∈ Finset.univ.filter P, ∫ q in E g j, f q ∂μ) =
      ∫ q in A g, f q ∂μ := by
    rw [hpartition, ← integral_indicator (hA g)]
    apply integral_congr_ae
    filter_upwards [] with q
    by_cases h : P (sel g q) <;> simp [A, h]
  have htotal : (Fintype.card L : ℝ) * (∫ q, f q ∂μ) =
      ∑ g, ∫ q in A g, f q ∂μ := by
    calc
      _ = ∑ g : L, ∑ j : I, ∫ q in E g j, f q ∂μ := by simp [hall]
      _ = ∑ j : I, ∑ g : L, ∫ q in E g j, f q ∂μ := Finset.sum_comm
      _ = ∑ j ∈ Finset.univ.filter P, ∑ g : L, ∫ q in E g j, f q ∂μ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : P j
        · simp [h]
        · simp [h, hc j h, E]
      _ = ∑ g : L, ∑ j ∈ Finset.univ.filter P, ∫ q in E g j, f q ∂μ :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => hgood g
  have hbound (g : L) : |∫ q in A g, f q ∂μ| ≤ B := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      _ ≤ ∫ _ in A g, (1 : ℝ) ∂μ :=
        integral_mono hfint.restrict.abs (integrable_const _) hf₁
      _ = (μ (A g)).toReal := by simp [measureReal_def]
      _ ≤ B := by
        rw [← ENNReal.toReal_ofReal hB]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb g)
  have hcard : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hcard
  calc
    _ = |(Fintype.card L : ℝ) * (∫ q, f q ∂μ)| := by rw [abs_mul, abs_of_pos hcard]
    _ = |∑ g, ∫ q in A g, f q ∂μ| := by rw [htotal]
    _ ≤ ∑ g, |∫ q in A g, f q ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : L, B := Finset.sum_le_sum fun g _ => hbound g
    _ = _ := by simp

end SigmaModel.ScreenDecay

