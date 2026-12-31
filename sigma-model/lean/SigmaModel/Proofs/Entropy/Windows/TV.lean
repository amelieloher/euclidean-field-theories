module

public import SigmaModel.Statements.Entropy.TotalVariation
public import SigmaModel.Proofs.Entropy.Windows.MeasureDifference
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# EntropyMixtureTV and EntropyMomentTV (P2:L4795, L5251, L5759–5767).

-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open EntropyWindows

private theorem tv_symm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : Bg.tv μ ν = Bg.tv ν μ := by simp only [Bg.tv, add_comm]

theorem EntropyMixtureTV.proof : EntropyMixtureTV.Stmt := by
  intro W X _ _ μ ν _ _ κ η _ _
  constructor
  · refine iSup₂_le fun A hA => ?_
    rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA η.aemeasurable]
    have mk := κ.measurable_coe hA
    have me := η.measurable_coe hA
    calc _ ≤ (∫⁻ w, (κ w A - η w A) ∂μ) + ∫⁻ w, (η w A - κ w A) ∂μ :=
          add_le_add (lintegral_sub_le _ _ me) (lintegral_sub_le _ _ mk)
      _ = ∫⁻ w, (κ w A - η w A) + (η w A - κ w A) ∂μ :=
          (lintegral_add_left (mk.sub me) _).symm
      _ ≤ _ := lintegral_mono fun w =>
          le_iSup₂_of_le (f := fun A (_ : MeasurableSet A) => (κ w A - η w A) + (η w A - κ w A))
            A hA le_rfl
  · refine iSup₂_le fun A hA => ?_
    rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
    have key : ∀ (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∫⁻ w, κ w A ∂μ) ≤ (∫⁻ w, κ w A ∂ν) + Bg.tv μ ν := by
      intro μ ν _ _
      calc (∫⁻ w, κ w A ∂μ) ≤ ∫⁻ w, κ w A ∂(μ + (ν - μ)) :=
            lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
        _ = (∫⁻ w, κ w A ∂ν) + ∫⁻ w, κ w A ∂(μ - ν) := by
            rw [measure_add_sub_balance, lintegral_add_measure]
        _ ≤ (∫⁻ w, κ w A ∂ν) + ∫⁻ _w, 1 ∂(μ - ν) := by
            gcongr; exact prob_le_one
        _ ≤ _ := by
            rw [lintegral_one]; gcongr; exact measure_sub_univ_le_tv μ ν
    have h1 := tsub_le_iff_left.2 (key μ ν)
    have h2 := tsub_le_iff_left.2 (key ν μ)
    rw [tv_symm ν μ] at h2
    rcases le_total (∫⁻ w, κ w A ∂μ) (∫⁻ w, κ w A ∂ν) with h | h
    · rw [tsub_eq_zero_of_le h, zero_add]; exact h2
    · rw [tsub_eq_zero_of_le h, add_zero]; exact h1

private theorem tv_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Bg.tv μ ν ≤ 1 := by
  refine iSup₂_le fun A _ => ?_
  rcases le_total (μ A) (ν A) with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]; exact tsub_le_self.trans prob_le_one
  · rw [tsub_eq_zero_of_le h, add_zero]; exact tsub_le_self.trans prob_le_one

/-- one side: Cauchy–Schwarz for the part of `μ` above `ν` -/
private theorem side {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂(μ - ν)‖ ≤
      (Bg.tv μ ν).toReal ^ (1 / 2 : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have : IsFiniteMeasure (μ - ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have hf' : MemLp f 2 (μ - ν) := hf.mono_measure Measure.sub_le
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ - ν) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun x => ‖f x‖) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun x => norm_nonneg _)
    (Filter.Eventually.of_forall fun x => zero_le_one)
    (by simpa using hf'.norm) (by simpa using memLp_const (1 : ℝ))
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have e1 : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂(μ - ν)) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
    simp only [Real.rpow_two]
    exact integral_mono_measure Measure.sub_le
      (Filter.Eventually.of_forall fun x => by positivity) hi
  have e2 : (μ - ν).real Set.univ ≤ (Bg.tv μ ν).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one μ ν)) (measure_sub_univ_le_tv μ ν)
  calc _ ≤ ∫ x, ‖f x‖ ∂(μ - ν) := norm_integral_le_integral_norm _
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂(μ - ν)) ^ (1 / 2 : ℝ) *
        ((μ - ν).real Set.univ) ^ (1 / 2 : ℝ) := by simpa using hC
    _ ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (Bg.tv μ ν).toReal ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := mul_comm _ _

theorem EntropyMomentTV.proof : EntropyMomentTV.Stmt := by
  intro X _ μ ν _ _ f hμ hν _
  have i1 : Integrable f μ := hμ.integrable (by norm_num)
  have i2 : Integrable f ν := hν.integrable (by norm_num)
  have j1 : Integrable f (μ - ν) := i1.mono_measure Measure.sub_le
  have j2 : Integrable f (ν - μ) := i2.mono_measure Measure.sub_le
  have h := congrArg (fun m : Measure X => ∫ x, f x ∂m) (measure_add_sub_balance μ ν)
  simp only [integral_add_measure i1 j2, integral_add_measure i2 j1] at h
  have h' : (∫ x, f x ∂μ) - ∫ x, f x ∂ν = (∫ x, f x ∂(μ - ν)) - ∫ x, f x ∂(ν - μ) := by
    linear_combination h
  rw [h', mul_add]
  refine (norm_sub_le _ _).trans (add_le_add (side μ ν f hμ) ?_)
  rw [tv_symm μ ν]; exact side ν μ f hν

end SigmaModel

