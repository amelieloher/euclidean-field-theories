module

public import SigmaModel.Proofs.Gap.Annulus.Vertex
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# General facts used by `GapRareStep`, P2:L6012–6022

The tower identity of nested prescriptions for functions, pulling out a factor which only
reads prescribed coordinates, and Cauchy–Schwarz against a probability measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapRareStep

open Gap

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

/-- The tower identity of nested prescriptions, for functions. -/
theorem lintegral_tower (h : GapAnnulus.Bounded v) {s t : v.Sites} (hst : s ⊆ t) (q : v.Array)
    {g : v.Array → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ z, g z ∂v.given t y ∂v.given s q = ∫⁻ z, g z ∂v.given s q := by
  conv_rhs => rw [← h.given_bind hst q]
  rw [Measure.lintegral_bind (h.measurable_given t).aemeasurable hg.aemeasurable]

/-- Under a prescription on `s`, a function of the coordinates in `s` is a constant factor. -/
theorem lintegral_given_mul [MeasurableSingletonClass X] (h : GapAnnulus.Bounded v)
    (s : v.Sites) (y : v.Array) {f g : v.Array → ℝ≥0∞} (hg : Measurable g)
    (hf : ∀ a b : v.Array, (∀ x ∈ s, a x = b x) → f a = f b) :
    ∫⁻ z, f z * g z ∂v.given s y = f y * ∫⁻ z, g z ∂v.given s y := by
  rw [← lintegral_const_mul _ hg]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_given s y] with z hz
  rw [hf z y hz]

/-- Cauchy–Schwarz against a probability measure. -/
theorem sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a : Ω → ℝ≥0∞} (ha : AEMeasurable a μ) :
    (∫⁻ x, a x ∂μ) ^ 2 ≤ ∫⁻ x, a x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, measure_univ, ENNReal.rpow_two,
    one_pow, ENNReal.one_rpow] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

end SigmaModel.GapRareStep
