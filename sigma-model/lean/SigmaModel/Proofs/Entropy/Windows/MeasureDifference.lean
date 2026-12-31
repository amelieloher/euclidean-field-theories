module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Finite-measure differences for EntropyMixtureTV and EntropyMomentTV (P2:L5251, L5763).

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.EntropyWindows

section
variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem measure_add_sub_balance : μ + (ν - μ) = ν + (μ - ν) := by
  have : IsFiniteMeasure (μ - ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - μ) := isFiniteMeasure_of_le ν Measure.sub_le
  have h := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν)
  rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_add]
  have := sub_eq_sub_iff_add_eq_add.1 h
  rw [this]; abel

theorem measure_sub_univ_le_tv : (μ - ν) Set.univ ≤ Bg.tv μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h0 : (μ - ν) s = 0 := Measure.sub_apply_eq_zero_of_isHahnDecomposition hs
  have h1 : (ν - μ) sᶜ = 0 := Measure.sub_apply_eq_zero_of_isHahnDecomposition hs.compl
  have h2 := congrArg (fun m : Measure X => m sᶜ) (measure_add_sub_balance μ ν)
  simp only [Measure.add_apply, h1, add_zero] at h2
  have h3 : (μ - ν) sᶜ = μ sᶜ - ν sᶜ := by
    rw [h2]; exact (ENNReal.add_sub_cancel_left (measure_ne_top _ _)).symm
  rw [← measure_add_measure_compl hs.measurableSet, h0, zero_add, h3]
  exact le_iSup₂_of_le (f := fun A (_ : MeasurableSet A) => (μ A - ν A) + (ν A - μ A)) sᶜ
    hs.measurableSet.compl le_self_add

end

end SigmaModel.EntropyWindows
