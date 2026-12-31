module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The mixture of finitely many laws over a uniform anchor

Support for `TiltProjectedCoupling`: the averages over the anchors of a square are integrals
over one probability space, the uniform anchor and then the sample of that anchor.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {G Ω : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace Ω] {Q : G → Measure Ω}

/-- A uniform anchor followed by the sample of that anchor. -/
@[expose] noncomputable def mix (Q : G → Measure Ω) : Measure (G × Ω) :=
  (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ x, (Q x).map (Prod.mk x)

theorem measurable_mix {β : Type*} [MeasurableSpace β] {f : G × Ω → β}
    (hf : ∀ x, Measurable fun ω => f (x, ω)) : Measurable f :=
  measurable_from_prod_countable_right hf

omit [MeasurableSingletonClass G] in
theorem lintegral_mix (f : G × Ω → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂mix Q = (∑ x, ∫⁻ ω, f (x, ω) ∂Q x) / (Fintype.card G : ℝ≥0∞) := by
  rw [mix, lintegral_smul_measure, lintegral_finsetSum_measure, ENNReal.div_eq_inv_mul,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => lintegral_map hf measurable_prodMk_left

omit [MeasurableSingletonClass G] in
theorem isProbabilityMeasure_mix [Nonempty G] (hQ : ∀ x, IsProbabilityMeasure (Q x)) :
    IsProbabilityMeasure (mix Q) := by
  constructor
  have h := lintegral_mix (Q := Q) (fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have e : ∀ x, (∫⁻ _, (1 : ℝ≥0∞) ∂Q x) = 1 := fun x => by
    have := hQ x
    rw [lintegral_one, measure_univ]
  rw [h]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by simp) (by simp)

theorem ae_mix {P : G × Ω → Prop} (h : ∀ x, ∀ᵐ ω ∂Q x, P (x, ω)) : ∀ᵐ z ∂mix Q, P z := by
  unfold mix
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun x _ => ?_) _
  exact (measurableEmbedding_prodMk_left x).ae_map_iff.mpr (h x)

end SigmaModel.TiltProjectedCoupling
