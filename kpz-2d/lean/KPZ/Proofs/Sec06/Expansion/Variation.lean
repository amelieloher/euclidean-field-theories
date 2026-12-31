module

public import KPZ.Defs.TrialOperators
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-! Algebra of weighted variation for the telescoping errors in Step 2 of the proof of Theorem 6.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

public theorem weightedVariation_add {n : ℕ} (W : (Fin n → Plane) → ℝ)
    (ν ρ : PositionMeasures n) :
    weightedVariation W (ν + ρ) ≤ weightedVariation W ν + weightedVariation W ρ := by
  simp only [weightedVariation, SignedMeasure.totalVariation_eq_variation, ← lintegral_add_measure]
  exact lintegral_mono' VectorMeasure.variation_add_le le_rfl

public theorem weightedVariation_sub {n : ℕ} (W : (Fin n → Plane) → ℝ)
    (ν ρ : PositionMeasures n) :
    weightedVariation W (ν - ρ) ≤ weightedVariation W ν + weightedVariation W ρ := by
  simp only [weightedVariation, SignedMeasure.totalVariation_eq_variation, ← lintegral_add_measure]
  exact lintegral_mono' VectorMeasure.variation_sub_le le_rfl

public theorem weightedVariation_smul {n : ℕ} (W : (Fin n → Plane) → ℝ)
    (c : ℝ) (ν : PositionMeasures n) :
    weightedVariation W (c • ν) = ENNReal.ofReal |c| * weightedVariation W ν := by
  simp only [weightedVariation, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  exact Real.enorm_eq_ofReal_abs c

public theorem weightedVariation_zero {n : ℕ} (W : (Fin n → Plane) → ℝ) :
    weightedVariation W (0 : PositionMeasures n) = 0 := by
  simp only [weightedVariation, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_zero,
    lintegral_zero_measure]

public theorem weightedVariation_sum {ι : Type*} {n : ℕ} (W : (Fin n → Plane) → ℝ)
    (S : Finset ι) (M : ι → PositionMeasures n) :
    weightedVariation W (∑ i ∈ S, M i) ≤ ∑ i ∈ S, weightedVariation W (M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, weightedVariation_zero, le_refl]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (weightedVariation_add W _ _).trans (add_le_add_right ih _)

public theorem variation_le_scheduleVariation {l : ℝ≥0∞} (T : ℝ) (i : ℕ)
    {n : ℕ} (ν : PositionMeasures n) :
    weightedVariation 1 ν ≤ weightedVariation (scheduleWeight l T i) ν := by
  apply lintegral_mono
  intro X
  apply ENNReal.ofReal_le_ofReal
  change 1 ≤ 1 + (Real.sqrt (min (smoothingSchedule l T i) (l.toReal ^ 2)))⁻¹ *
    ∑ a, torusNorm l (X a)
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg))

public theorem projected_zero (l : ℝ≥0∞) (n : ℕ) :
    IsProjectedMeasure l (0 : PositionMeasures n) := VectorMeasure.map_zero _

public theorem projected_add {l : ℝ≥0∞} {n : ℕ} {ν ρ : PositionMeasures n}
    (hν : IsProjectedMeasure l ν) (hρ : IsProjectedMeasure l ρ) :
    IsProjectedMeasure l (ν + ρ) := by
  change (ν + ρ).map (projectPositions l) = _
  rw [VectorMeasure.map_add, hν, hρ]

public theorem projected_smul {l : ℝ≥0∞} {n : ℕ} {ν : PositionMeasures n}
    (hν : IsProjectedMeasure l ν) (c : ℝ) : IsProjectedMeasure l (c • ν) := by
  change (c • ν).map (projectPositions l) = _
  rw [VectorMeasure.map_smul, hν]

public theorem projected_sub {l : ℝ≥0∞} {n : ℕ} {ν ρ : PositionMeasures n}
    (hν : IsProjectedMeasure l ν) (hρ : IsProjectedMeasure l ρ) :
    IsProjectedMeasure l (ν - ρ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ρ]
  exact projected_add hν (projected_smul hρ _)

public theorem projected_sum {ι : Type*} {l : ℝ≥0∞} {n : ℕ} (S : Finset ι)
    (M : ι → PositionMeasures n) (hM : ∀ i ∈ S, IsProjectedMeasure l (M i)) :
    IsProjectedMeasure l (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact projected_zero l n
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact projected_add (hM j (Finset.mem_insert_self _ _))
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

end KPZ.Expansion
