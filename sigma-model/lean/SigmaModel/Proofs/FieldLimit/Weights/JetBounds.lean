module

public import SigmaModel.Statements.FieldLimit.Weights
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Weighted planar jets and integrability for L7892 and L7942–L7946. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Every derivative in a finite field jet is bounded by the budget. -/
theorem fieldJet_pointwise {j k : ℕ} {f : E2 → ℝ} (hk : k ≤ j)
    (hf : fieldJet j f < ⊤) (x : E2) :
    (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖ ≤ (fieldJet j f).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  refine (le_iSup (fun x : E2 =>
    ENNReal.ofReal ((1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖)) x).trans ?_
  unfold fieldJet
  exact Finset.single_le_sum (f := fun i : ℕ => ⨆ y : E2,
    ENNReal.ofReal ((1 + ‖y‖) ^ 8 * ‖iteratedFDeriv ℝ i f y‖))
    (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))

/-- A common derivative budget bounds the finite sum defining the jet. -/
theorem fieldJet_le_of_pointwise {j : ℕ} {f : E2 → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖ ≤ A) :
    fieldJet j f ≤ ENNReal.ofReal ((j + 1 : ℕ) * A) := by
  unfold fieldJet
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal A := by
      exact Finset.sum_le_sum fun k hk => iSup_le fun x =>
        ENNReal.ofReal_le_ofReal (hf k (by simpa using hk) x)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hA)]
      simp

/-- The weight of order eight has finite integral on the plane. -/
theorem integrable_fieldDecay : Integrable (fun x : E2 => ((1 + ‖x‖) ^ 8)⁻¹) := by
  have hi : Integrable (fun x : E2 => (1 + ‖x‖) ^ (-(8 : ℝ))) :=
    integrable_one_add_norm (by norm_num [E2])
  convert hi using 1
  ext x
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

/-- A pointwise weighted norm bound yields integrability and an integral bound. -/
theorem fieldDecay_integral_bound {F : Type*} [NormedAddCommGroup F]
    {g : E2 → F} {A : ℝ} (hg : Continuous g)
    (hb : ∀ x, (1 + ‖x‖) ^ 8 * ‖g x‖ ≤ A) :
    Integrable g ∧ (∫ x, ‖g x‖) ≤ A * ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹ := by
  have hp (x : E2) : ‖g x‖ ≤ A * ((1 + ‖x‖) ^ 8)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa [mul_comm] using hb x
  have hi := integrable_fieldDecay.const_mul A
  have hgi := hi.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hp)
  exact ⟨hgi, by rw [← integral_const_mul]; exact integral_mono hgi.norm hi hp⟩

/-- Integrability of the same weighted envelope controls the second moment. -/
theorem fieldDecay_square_bound {F : Type*} [NormedAddCommGroup F]
    {g : E2 → F} {A : ℝ} (hg : Continuous g)
    (hb : ∀ x, (1 + ‖x‖) ^ 8 * ‖g x‖ ≤ A) :
    MemLp g 2 volume ∧ (∫ x, ‖g x‖ ^ 2) ≤ A ^ 2 * ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹ := by
  obtain ⟨hi, hI⟩ := fieldDecay_integral_bound hg hb
  have hpoint (x : E2) : ‖g x‖ ≤ A := by
    have hw : 1 ≤ (1 + ‖x‖) ^ 8 := one_le_pow₀ (by linarith [norm_nonneg x])
    exact (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg (g x)) :
      ‖g x‖ ≤ (1 + ‖x‖) ^ 8 * ‖g x‖).trans (hb x)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hpoint 0)
  have hsq (x : E2) : ‖g x‖ ^ 2 ≤ A * ‖g x‖ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hpoint x) (norm_nonneg _)
  have hsqInt : Integrable (fun x => ‖g x‖ ^ 2) :=
    (hi.norm.const_mul A).mono' (hg.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq x)
  refine ⟨(memLp_norm_iff hg.aestronglyMeasurable).mp
    ((memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).mpr hsqInt), ?_⟩
  calc
    _ ≤ ∫ x, A * ‖g x‖ := integral_mono hsqInt (hi.norm.const_mul A) hsq
    _ ≤ _ := by rw [integral_const_mul, pow_two, mul_assoc]; gcongr

end SigmaModel
