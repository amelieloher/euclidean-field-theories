module

public import SigmaModel.Statements.Prob.Sampling
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One rejection proposal
P2:L5670–5674. Integrate the uniform seed and sum the geometric series.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbRejectionTools

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The acceptance event for a measurable threshold has mass given by its density. -/
theorem acceptance_mass (t : X → ℝ) (ht : Measurable t)
    (hb : ∀ x, 0 ≤ t x ∧ t x ≤ 1) (B : Set X) (hB : MeasurableSet B) :
    (ν.prod (volume : Measure unitInterval))
        {z | (z.2 : ℝ) ≤ t z.1 ∧ z.1 ∈ B} =
      ∫⁻ x in B, ENNReal.ofReal (t x) ∂ν := by
  have hm : MeasurableSet {z : X × unitInterval | (z.2 : ℝ) ≤ t z.1} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd) (ht.comp measurable_fst)
  have hA : MeasurableSet {z : X × unitInterval | (z.2 : ℝ) ≤ t z.1 ∧ z.1 ∈ B} :=
    hm.inter (measurable_fst hB)
  rw [Measure.prod_apply hA, ← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    let tx : unitInterval := ⟨t x, hb x⟩
    have he : Prod.mk x ⁻¹' {z : X × unitInterval | (z.2 : ℝ) ≤ t z.1 ∧ z.1 ∈ B} =
        Iic tx := by
      ext u
      change ((u : ℝ) ≤ t x ∧ x ∈ B) ↔ (u : ℝ) ≤ t x
      simp [hx]
    rw [he, unitInterval.volume_Iic]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' {z : X × unitInterval | (z.2 : ℝ) ≤ t z.1 ∧ z.1 ∈ B} =
        ∅ := by
      ext u
      simp [hx]
    rw [he, measure_empty]

/-- For a normalized nonnegative density, the probability of a rejection is 1 - 1/C. -/
theorem rejection_mass [IsProbabilityMeasure ν] (f : X → ℝ) (C : ℝ) (hC : 1 ≤ C) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hi : (∫ x, f x ∂ν) = 1) :
    (ν.prod (volume : Measure unitInterval)) {z | f z.1 / C < (z.2 : ℝ)} =
      ENNReal.ofReal (1 - 1/C) := by
  have hCp : 0 < C := by linarith
  have ht : Measurable (fun x => f x / C) := hf.div_const _
  have htb (x : X) : 0 ≤ f x / C ∧ f x / C ≤ 1 :=
    ⟨div_nonneg (hb x).1 hCp.le, (div_le_one hCp).mpr (hb x).2⟩
  have ha := acceptance_mass ν (fun x => f x / C) ht htb Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Measure.restrict_univ] at ha
  have hfi : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hb x).1]
      exact (hb x).2)
  have hv : (∫⁻ x, ENNReal.ofReal (f x / C) ∂ν) = ENNReal.ofReal (1/C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi.div_const C)
      (ae_of_all _ fun x => (htb x).1), integral_div, hi]
  rw [hv] at ha
  have he : {z : X × unitInterval | f z.1 / C < (z.2 : ℝ)} =
      {z | (z.2 : ℝ) ≤ f z.1 / C}ᶜ := by
    ext z
    simp [not_le]
  have hm : MeasurableSet {z : X × unitInterval | (z.2 : ℝ) ≤ f z.1 / C} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd) (ht.comp measurable_fst)
  rw [he, measure_compl hm (measure_ne_top _ _), measure_univ, ha]
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

/-- Geometric sum of the masses of reached proposals. -/
theorem rejection_geometric (C : ℝ) (hC : 1 ≤ C) :
    (∑' k : ℕ, ENNReal.ofReal (1 - 1/C) ^ k) = ENNReal.ofReal C := by
  have hCp : 0 < C := by linarith
  have hp : 1/C ≤ 1 := (div_le_one hCp).mpr hC
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp)]
  rw [show (1 : ℝ) - (1 - 1/C) = C⁻¹ by ring,
    ENNReal.ofReal_inv_of_pos hCp, inv_inv]

end SigmaModel.ProbRejectionTools
