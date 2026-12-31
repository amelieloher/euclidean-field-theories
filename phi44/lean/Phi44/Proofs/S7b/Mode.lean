module

public import Phi44.Defs.S7b.ModeShift
import Phi44.Proofs.S7b.Mode.Energy
import Phi44.Proofs.S7b.Mode.Transport

/-! The shift by the mode in Step 1 of Propositions 7.13 and 7.14
(paper, lines 1412–1420 and 1575–1578). -/

open MeasureTheory
open scoped ContDiff Matrix

namespace Phi44.Proofs

public theorem modeShift : Phi44.ModeShift.Stmt := by
  intro K b _ n _ m ε H hH hdom p q hq
  have hreg := hH.1.2.1
  have hdiff := hreg.1.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  let a := H q - H 0 + 1 / 2 * ∑ y, ((blockAvg b n *ᵥ q) y - p y) ^ 2
  have hplus (v : TorusField n) :=
    modeShift_rgStep hdom (measurePreserving_add_left volume q) (measurableEmbedding_addLeft q)
      (modeShift_potential_plus hdiff hq v)
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_id.neg, ?_⟩
    simpa using Real.map_volume_mul_left (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
  have hreflect : MeasurePreserving (fun z : TorusField (b * n) => q - z) volume volume := by
    have he : (fun z : TorusField (b * n) => q - z) =
        (fun z => q + z) ∘ (fun z y => -z y) := by
      funext z y
      rw [Pi.sub_apply, Function.comp_apply, Pi.add_apply, sub_eq_add_neg]
    rw [he]
    exact (measurePreserving_add_left volume q).comp
      (volume_preserving_pi (fun _ : TorusSite (b * n) => hneg))
  have hminus (v : TorusField n) :=
    modeShift_rgStep hdom hreflect (measurableEmbedding_subLeft q)
      (modeShift_potential_minus hdiff hq v)
  refine ⟨?_, ?_, modeShift_mixture K m ε hH hq, ⟨a, ?_⟩, ?_⟩
  · exact (stepDomain_iff_hasGibbsDensity b _).mpr (fun v => (hplus v).1)
  · exact (stepDomain_iff_hasGibbsDensity b _).mpr (fun v => (hminus v).1)
  · intro v
    constructor
    · rw [(hplus v).2]
      change _ + (a - _) = _
      ring
    · rw [(hminus v).2]
      change _ + (a + _) = _
      ring
  · intro v
    have hmeas : Measurable (conditionalPotential b H (p + v)) := by
      let L : TorusField (b * n) →L[ℝ] TorusField n := (blockAvg b n).mulVecLin.toContinuousLinearMap
      have hsq (y : TorusSite n) :
          Continuous (fun z : TorusField (b * n) => ((blockAvg b n *ᵥ z) y - (p + v) y) ^ 2) :=
        (((ContinuousLinearMap.proj y).comp L).continuous.sub continuous_const).pow 2
      exact (hreg.1.continuous.add
        (continuous_const.mul (continuous_finsetSum _ fun y _ => hsq y))).measurable
    exact modeShift_law_transfer hmeas q (modeShift_potential_plus hdiff hq v)

end Phi44.Proofs
