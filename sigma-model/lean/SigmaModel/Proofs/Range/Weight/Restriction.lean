module

public import SigmaModel.Proofs.Range.Weight.Norms

/-! Continuous restriction on form L², used in RelaxHeatComponent
at P2:L6554. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangeWeight

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)}

theorem formRestrict_ae (A : Finset ι) (X : FormL2 μ) :
    (formRestrict A X : Config ι n × ι → EuclideanSpace ℂ (Fin n)) =ᵐ[
      μ.prod Measure.count] (Prod.snd ⁻¹' (A : Set ι)).indicator X :=
  MemLp.coeFn_toLp _

theorem formRestrict_norm_le (A : Finset ι) (X : FormL2 μ) :
    ‖formRestrict A X‖ ≤ ‖X‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _) |>.2
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
  filter_upwards [formRestrict_ae A X] with z hz
  rw [hz]
  by_cases h : z ∈ Prod.snd ⁻¹' (A : Set ι)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

@[expose] noncomputable def formRestrictCLM (A : Finset ι) : FormL2 μ →L[ℂ] FormL2 μ :=
  LinearMap.mkContinuous
    { toFun := formRestrict A
      map_add' := fun X Y => by
        apply Lp.ext
        filter_upwards [formRestrict_ae A (X + Y), formRestrict_ae A X,
          formRestrict_ae A Y, Lp.coeFn_add X Y,
          Lp.coeFn_add (formRestrict A X) (formRestrict A Y)] with z hXY hX hY hadd hadd'
        rw [hXY, hadd', Pi.add_apply, hX, hY]
        by_cases hz : z ∈ Prod.snd ⁻¹' (A : Set ι)
        · simpa only [Set.indicator_of_mem hz, Pi.add_apply] using hadd
        · simp only [Set.indicator_of_notMem hz, add_zero]
      map_smul' := fun a X => by
        apply Lp.ext
        filter_upwards [formRestrict_ae A (a • X), formRestrict_ae A X,
          Lp.coeFn_smul a X, Lp.coeFn_smul a (formRestrict A X)] with z hAX hX hsm hsm'
        change formRestrict A (a • X) z = (a • formRestrict A X) z
        rw [hAX, hsm', Pi.smul_apply, hX]
        by_cases hz : z ∈ Prod.snd ⁻¹' (A : Set ι)
        · simpa only [Set.indicator_of_mem hz, Pi.smul_apply] using hsm
        · simp only [Set.indicator_of_notMem hz, smul_zero] }
    1 (fun X => by
      change ‖formRestrict A X‖ ≤ 1 * ‖X‖
      rw [one_mul]
      exact formRestrict_norm_le A X)

@[simp] theorem formRestrictCLM_apply (A : Finset ι) (X : FormL2 μ) :
    formRestrictCLM A X = formRestrict A X := rfl

end SigmaModel.RangeWeight
