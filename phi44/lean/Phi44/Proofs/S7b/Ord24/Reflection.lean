module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Reflection of the shifted conditional laws

Negating both fields sends the parameter `s` to `-s` (paper line 1429).
A reflected joint cumulant gains the product of the signs of its factors.
-/

open MeasureTheory Finset
open scoped Matrix ENNReal

namespace Phi44.Proofs.Ord24

private theorem map_tilted_equiv {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (e : E ≃ᵐ E) (he : MeasurePreserving e μ μ) {f : E → ℝ} (hf : Measurable f) :
    (μ.tilted (f ∘ e)).map e = μ.tilted f := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  let Z := ∫ x, Real.exp (f x) ∂μ
  have hZ : (∫ x, Real.exp ((f ∘ e) x) ∂μ) = Z :=
    he.integral_comp' (fun y => Real.exp (f y))
  have hd : Measurable fun x => ENNReal.ofReal (Real.exp (f x) / Z) :=
    ((Real.continuous_exp.measurable.comp hf).div_const Z).ennreal_ofReal
  rw [Measure.tilted, Measure.tilted, hZ, lintegral_map hg e.measurable]
  have hde : Measurable (fun x => ENNReal.ofReal (Real.exp ((f ∘ e) x) / Z)) :=
    hd.comp e.measurable
  have hge : Measurable (fun x => g (e x)) := hg.comp e.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hde hge,
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  exact he.lintegral_comp (hd.mul hg)

/-- Reflection of the conditional law in Step 1, line 1429. -/
public theorem conditionalLaw_reflect {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : Continuous H) (hEven : ∀ z, H (-z) = H z)
    (φ : TorusField (b * N)) (s u : ℝ) (p : TorusField N) :
    (conditionalLaw b (shiftedEnergy H φ s u) p).map (fun z => -z) =
      conditionalLaw b (shiftedEnergy H φ (-s) u) (-p) := by
  let e : TorusField (b * N) ≃ᵐ TorusField (b * N) := MeasurableEquiv.neg _
  have he : MeasurePreserving e volume volume :=
    volume_preserving_pi (fun _ : TorusSite (b * N) => Measure.measurePreserving_neg (volume : Measure ℝ))
  have hpot (z : TorusField (b * N)) :
      conditionalPotential b (shiftedEnergy H φ (-s) u) (-p) (e z) =
        conditionalPotential b (shiftedEnergy H φ s u) p z := by
    change conditionalPotential b (shiftedEnergy H φ (-s) u) (-p) (-z) = _
    unfold conditionalPotential
    have hq : (∑ y, ((blockAvg b N *ᵥ (-z)) y - (-p) y) ^ 2) =
        ∑ y, ((blockAvg b N *ᵥ z) y - p y) ^ 2 := by
      refine sum_congr rfl fun y _ => ?_
      simp only [Matrix.mulVec_neg, Pi.neg_apply]
      ring
    rw [hq]
    simp only [shiftedEnergy, evenIncrement, oddIncrement, sub_neg_eq_add, ← sub_eq_add_neg, map_neg, hEven]
    ring
  have hm : Continuous (conditionalPotential b (shiftedEnergy H φ (-s) u) (-p)) := by
    unfold conditionalPotential shiftedEnergy evenIncrement oddIncrement
    have hT (y : TorusSite N) : Continuous fun z : TorusField (b * N) => (blockAvg b N *ᵥ z) y :=
      ((ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap).continuous
    fun_prop
  unfold conditionalLaw gibbsLaw
  let f := fun z => -conditionalPotential b (shiftedEnergy H φ (-s) u) (-p) z
  change (volume.tilted (fun z => -conditionalPotential b (shiftedEnergy H φ s u) p z)).map e = volume.tilted f
  have hf : (fun z => -conditionalPotential b (shiftedEnergy H φ s u) p z) = f ∘ e :=
    funext fun z => congrArg Neg.neg (hpot z).symm
  rw [hf]
  exact map_tilted_equiv e he hm.measurable.neg

/-- A change of variables by pushforward multiplies each factor by its
reflection sign. Every moment in the partition formula is integrable. -/
public theorem cumulant_map_sign {E I : Type*} [MeasurableSpace E] [Fintype I] [DecidableEq I]
    (μ : Measure E) (e : E → E) (he : Measurable e)
    (F : I → E → ℝ) (hF : HasJointMoments (μ.map e) F)
    (sgn : I → ℝ) (href : ∀ i x, F i (e x) = sgn i * F i x) :
    jointCumulant (μ.map e) F = (∏ i, sgn i) * jointCumulant μ F := by
  unfold jointCumulant
  rw [mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have hQ (Q : Finset I) :
      (∫ x, ∏ i ∈ Q, F i x ∂μ.map e) = (∏ i ∈ Q, sgn i) * ∫ x, ∏ i ∈ Q, F i x ∂μ := by
    rw [integral_map he.aemeasurable (hF Q).aestronglyMeasurable]
    simp_rw [href, prod_mul_distrib, integral_const_mul]
  simp_rw [hQ, prod_mul_distrib]
  have hprod : (∏ Q ∈ P.parts, ∏ i ∈ Q, sgn i) = ∏ i, sgn i := by
    simpa only [id_eq, P.biUnion_parts] using
      (prod_biUnion (f := sgn) P.supIndep.pairwiseDisjoint).symm
  rw [hprod]
  ring

end Phi44.Proofs.Ord24
