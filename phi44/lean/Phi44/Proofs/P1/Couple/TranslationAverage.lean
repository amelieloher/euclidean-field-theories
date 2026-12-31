module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Uniform translation of the torus coupling

Averaging over the finite group of translations preserves the marginals
and the squared wave errors, as used in Theorem C, paper line 3348.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {G Ω : Type*} [Fintype G] [AddGroup G] [MeasurableSpace Ω]

/-- The uniform average of the translates of a measure under a measurable
action of a finite group. -/
public noncomputable def couplingAverage (shift : G → Ω → Ω) (μ : Measure Ω) : Measure Ω :=
  (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ y, μ.map (shift y)

omit [AddGroup G] in
private theorem couplingAverage_integral (shift : G → Ω → Ω) (hshift : ∀ y, Measurable (shift y))
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂couplingAverage shift μ) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ y, ∫⁻ z, f (shift y z) ∂μ := by
  rw [couplingAverage, lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun y _ => lintegral_map hf (hshift y)

/-- The averaged law is invariant under every shift of the finite group. -/
public theorem couplingAverage_invariant (shift : G → Ω → Ω) (hshift : ∀ y, Measurable (shift y))
    (hadd : ∀ x y, shift y ∘ shift x = shift (y + x)) (μ : Measure Ω) (y : G) :
    (couplingAverage shift μ).map (shift y) = couplingAverage shift μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hshift y), couplingAverage_integral shift hshift μ hf]
  have hcomp : Measurable (fun z => f (shift y z)) := hf.comp (hshift y)
  rw [couplingAverage_integral shift hshift μ hcomp]
  congr 1
  have he (x : G) : (∫⁻ z, f (shift y (shift x z)) ∂μ) = ∫⁻ z, f (shift (y + x) z) ∂μ := by
    exact lintegral_congr fun z => congrArg f (congrFun (hadd x y) z)
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addLeft y) (fun x => ∫⁻ z, f (shift x z) ∂μ)

/-- Any common expectation of the translated laws is preserved by the
average. For a character wave this applies to the squared magnitude. -/
public theorem couplingAverage_integral_eq (shift : G → Ω → Ω) (hshift : ∀ y, Measurable (shift y))
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (he : ∀ y, (∫⁻ z, f (shift y z) ∂μ) = c) :
    (∫⁻ z, f z ∂couplingAverage shift μ) = c := by
  rw [couplingAverage_integral shift hshift μ hf]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hcard : (Fintype.card G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

/-- Uniform translation preserves total probability. -/
public theorem couplingAverage_isProbability (shift : G → Ω → Ω)
    (hshift : ∀ y, Measurable (shift y)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (couplingAverage shift μ) := by
  constructor
  have h := couplingAverage_integral_eq shift hshift μ measurable_const 1
    (f := fun _ => 1) (fun _ => by rw [lintegral_const, measure_univ, mul_one])
  simpa only [lintegral_const, one_mul] using h

/-- A common pushforward of the translated laws is a pushforward of the
average. In particular this applies to either invariant marginal. -/
public theorem couplingAverage_marginal {F : Type*} [MeasurableSpace F]
    (shift : G → Ω → Ω) (hshift : ∀ y, Measurable (shift y))
    (μ : Measure Ω) (ν : Measure F) {p : Ω → F} (hp : Measurable p)
    (h : ∀ y, μ.map (p ∘ shift y) = ν) : (couplingAverage shift μ).map p = ν := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hp]
  apply couplingAverage_integral_eq shift hshift μ
  · exact hf.comp hp
  · intro y
    rw [← h y, lintegral_map hf (hp.comp (hshift y))]
    rfl

end Phi44.Proofs
