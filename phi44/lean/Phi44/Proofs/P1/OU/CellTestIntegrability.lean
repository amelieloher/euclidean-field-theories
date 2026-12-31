module

public import Phi44.Proofs.P1.OU.GeneralCellVariance
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability of a bounded-moment field test

A uniform first-moment bound for the spins and an integrable spatial
weight imply absolute integrability before taking any comparison.
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace Phi44.Proofs

private theorem ou_eval_cell_measurable (R : ℝ) :
    Measurable (fun z : Space × Field => z.2 (floorSite R z.1)) := by
  have hm : Measurable (floorSite R) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
  let f := fun x (z : Space × Field) => ((floorSite R) ⁻¹' ({x} : Set Site)).indicator
    (fun _ => z.2 x) z.1
  have h (z : Space × Field) : (∑' x : Site, f x z) = z.2 (floorSite R z.1) := by
    rw [tsum_eq_single (floorSite R z.1)]
    · exact indicator_of_mem rfl _
    · intro x hx
      exact indicator_of_notMem (fun hh => hx hh.symm) _
  simp_rw [← h]
  apply Measurable.tsum
  intro x
  have hh : f x = ((fun z : Space × Field => floorSite R z.1) ⁻¹' ({x} : Set Site)).indicator
    (fun z => z.2 x) := rfl
  rw [hh]
  exact ((measurable_pi_apply x).comp measurable_snd).indicator ((hm.comp measurable_fst) (measurableSet_singleton x))

/-- The measured piecewise constant field can be integrated absolutely
against any integrable spatial weight, almost surely. -/
public theorem ou_cell_test_integrable_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Field} (hX : AEMeasurable X P)
    (R : ℝ) (f : Space → ℝ) (hf : Integrable f) {C : ℝ}
    (hM : ∀ x : Site, Integrable (fun w => X w x) P ∧ (∫ w, |X w x| ∂P) ≤ C) :
    ∀ᵐ w ∂P, Integrable (fun y : Space => f y * (R * X w (floorSite R y))) := by
  let F := fun z : Space × Ω => f z.1 * (R * X z.2 (floorSite R z.1))
  have hF : AEStronglyMeasurable F (volume.prod P) :=
    (hf.aemeasurable.comp_fst.mul (aemeasurable_const.mul
      ((ou_eval_cell_measurable R).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
        hX.comp_snd)))).aestronglyMeasurable
  have hI : Integrable F (volume.prod P) := by
    refine (integrable_prod_iff hF).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (((hM (floorSite R y)).1).const_mul R).const_mul (f y)
    · apply (hf.abs.const_mul (|R| * C)).mono' hF.norm.integral_prod_right'
      filter_upwards with y
      change ‖∫ w, ‖f y * (R * X w (floorSite R y))‖ ∂P‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [norm_mul, Real.norm_eq_abs, ← mul_assoc, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hM (floorSite R y)).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  exact (integrable_prod_iff hI.swap.aestronglyMeasurable).mp hI.swap |>.1

/-- The absolutely convergent tested integral is almost surely
measurable by its cell-sum representation. -/
public theorem ou_cell_test_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Field} (hX : AEMeasurable X P)
    (R : ℝ) (f : Space → ℝ)
    (hI : ∀ᵐ w ∂P, Integrable (fun y : Space => f y * (R * X w (floorSite R y)))) :
    AEStronglyMeasurable (fun w => ∫ y, f y * (R * X w (floorSite R y))) P := by
  have he : (fun w => ∑' x : Site, ouCellFunctionCoef f R x * X w x) =ᵐ[P]
      fun w => ∫ y, f y * (R * X w (floorSite R y)) := by
    filter_upwards [hI] with w hw
    exact (ou_hasSum_general_cells hw).tsum_eq
  exact (AEStronglyMeasurable.tsum fun x => ((measurable_pi_apply x).comp_aemeasurable hX).aestronglyMeasurable.const_mul _).congr he

end Phi44.Proofs
