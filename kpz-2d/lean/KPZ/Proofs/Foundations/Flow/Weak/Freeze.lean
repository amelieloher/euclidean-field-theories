module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Foundations.Probability.Freezing
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Freezing an independent noise strip

A function of a past state and of the noise in a disjoint strip can be integrated first
over the strip. A second-moment bound for the resulting sections yields a second-moment
bound for the corresponding random increment.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {Ω : Type} [m : MeasurableSpace Ω] {m₁ m₂ : MeasurableSpace Ω}
  {P : @Measure Ω m} [@IsProbabilityMeasure Ω m P]

/-- Moment transfer from a frozen past and future to the diagonal with respect to the
ambient probability, together with the conditional mean formula. -/
public theorem flowWeak_freeze_step (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m)
    (hind : Indep m₁ m₂ P) {F : Ω × Ω → ℝ} (hF : Measurable[m₁.prod m₂] F)
    {B : Ω → ℝ} (hB : Integrable B P)
    (hBn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hfi : ∀ᵐ ω ∂P, MemLp (fun z => F (ω, z)) 2 (@Measure.trim Ω m₂ m P h₂))
    (hfB : ∀ᵐ ω ∂P, (∫ z, F (ω, z) ^ 2 ∂(@Measure.trim Ω m₂ m P h₂)) ≤ B ω) :
    MemLp (fun ω => F (ω, ω)) 2 P ∧
    (∫ ω, F (ω, ω) ^ 2 ∂P) ≤ ∫ ω, B ω ∂P ∧
    condExp m₁ P (fun ω => F (ω, ω)) =ᵐ[P] fun ω => ∫ z, F (ω, z) ∂(@Measure.trim Ω m₂ m P h₂) := by
  let μ := @Measure.trim Ω m₂ m P h₂
  have hid : @Measurable Ω Ω m m₂ id := measurable_id'' h₂
  have hind' : Indep m₁ (m₂.comap id) P := by simpa only [MeasurableSpace.comap_id] using hind
  obtain ⟨hl, hc⟩ := @freezing Ω Ω m m₂ P _ id hid μ (trim_eq_map h₂).symm m₁ h₁ hind'
  let a (p : Ω × Ω) := ENNReal.ofReal (F p ^ 2)
  have ha : Measurable[m₁.prod m₂] a := (hF.pow_const 2).ennreal_ofReal
  have hall := hl a ha univ MeasurableSet.univ
  simp only [Measure.restrict_univ, id_eq, a] at hall
  have hid₁ : @Measurable Ω Ω m m₁ id := measurable_id'' h₁
  have hfM : Measurable[m] (fun ω => F (ω, ω)) := hF.comp (hid₁.prodMk hid)
  have hlin : (∫⁻ ω, ENNReal.ofReal (F (ω, ω) ^ 2) ∂P) ≤ ENNReal.ofReal (∫ ω, B ω ∂P) := by
    rw [hall, ofReal_integral_eq_lintegral_ofReal hB hBn]
    apply lintegral_mono_ae
    filter_upwards [hfi, hfB] with ω hi hb
    have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).1 hi
    rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsq : Integrable (fun ω => F (ω, ω) ^ 2) P := by
    refine ⟨(hfM.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hLp := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).2 hsq
  refine ⟨hLp, ?_, hc F hF (hLp.integrable (by norm_num))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hBn)).mp hlin

end KPZ.Foundations
