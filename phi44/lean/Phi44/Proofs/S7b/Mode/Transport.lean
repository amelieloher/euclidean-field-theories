module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Transport of the partition function, conditional law and transfer matrix
under the change of variables in paper lines 1417–1420 and 1577. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

public theorem modeShift_rgStep {H V : TorusField (b * n) → ℝ}
    (hH : StepDomain b n H) {p v : TorusField n} {c : ℝ} {e : TorusField (b * n) → TorusField (b * n)}
    (he : MeasurePreserving e volume volume) (hemb : MeasurableEmbedding e)
    (hpot : ∀ z, conditionalPotential b H p (e z) = conditionalPotential b V v z + c) :
    HasGibbsDensity (conditionalPotential b V v) ∧ rgStep b n H p = rgStep b n V v + c := by
  let W := conditionalPotential b H p
  let U := conditionalPotential b V v
  have hW : HasGibbsDensity W := (stepDomain_iff_hasGibbsDensity b H).mp hH p
  have hkernel (z : TorusField (b * n)) : Real.exp (-W (e z)) = Real.exp (-c) * Real.exp (-U z) := by
    change Real.exp (-conditionalPotential b H p (e z)) = _
    rw [hpot, ← Real.exp_add]
    change Real.exp (-(U z + c)) = _
    rw [neg_add, add_comm]
  have hcomp := (he.integrable_comp_emb hemb).mpr hW.1
  simp only [Function.comp_def, hkernel] at hcomp
  have hU : HasGibbsDensity U := (hasGibbsDensity_iff_integrable U).mpr
    ((integrable_const_mul_iff (Ne.isUnit (Real.exp_pos (-c)).ne') _).mp hcomp)
  refine ⟨hU, ?_⟩
  have hZ := he.integral_comp hemb (fun z => Real.exp (-W z))
  simp only [hkernel, integral_const_mul] at hZ
  have hstep (F : TorusField (b * n) → ℝ) (r : TorusField n) :
      rgStep b n F r = -Real.log (∫ z, Real.exp (-conditionalPotential b F r z)) := by
    simp only [rgStep, conditionalPotential, neg_add']
  rw [hstep, hstep]
  change -(Real.log (∫ z, Real.exp (-W z))) = -(Real.log (∫ z, Real.exp (-U z))) + c
  rw [← hZ, Real.log_mul (Real.exp_pos _).ne' hU.2.ne', Real.log_exp]
  ring

private theorem tilted_add_const {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  have hZ : (∫ y, Real.exp (f y + c) ∂μ) = Real.exp c * ∫ y, Real.exp (f y) ∂μ := by
    simp_rw [Real.exp_add, mul_comm (Real.exp (f _)) (Real.exp c), integral_const_mul]
  rw [hZ, Real.exp_add, mul_comm (Real.exp (f x)), mul_div_mul_left _ _ (Real.exp_pos c).ne']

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

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem sitePartial_translate_const (q : X → ℝ) (c : ℝ) (F : (X → ℝ) → ℝ) (x : X) :
    sitePartial x (fun z => F (q + z) + c) = fun z => sitePartial x F (q + z) := by
  funext z
  rw [sitePartial, fderiv_add_const, fderiv_comp_add_left]
  rfl

private theorem hsOperator_translate_const {k : ℕ} (q : X → ℝ) (c : ℝ)
    (W : (X → ℝ) → ℝ) (u : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) (I : Fin k → X) :
    hsOperator (fun x => W (q + x) + c) (fun x => u (q + x)) z I = hsOperator W u (q + z) I := by
  have first (F : (X → ℝ) → ℝ) (x : X) :
      sitePartial x (fun z => F (q + z)) = fun z => sitePartial x F (q + z) := by
    simpa only [add_zero] using sitePartial_translate_const q 0 F x
  simp only [hsOperator, sitePartial_translate_const, first (fun ψ => u ψ I), first]

omit [DecidableEq X] in
private theorem gibbsLaw_translate_const (q : X → ℝ) (c : ℝ) {W : (X → ℝ) → ℝ}
    (hW : Measurable W) :
    gibbsLaw W = (gibbsLaw (fun z => W (q + z) + c)).map (fun z => q + z) := by
  let e : (X → ℝ) ≃ᵐ (X → ℝ) := MeasurableEquiv.addLeft q
  rw [gibbsLaw, gibbsLaw]
  simp only [neg_add, tilted_add_const]
  exact (map_tilted_equiv e (measurePreserving_add_left volume q) hW.neg).symm

public theorem modeShift_law_transfer {H V : TorusField (b * n) → ℝ} {p v : TorusField n}
    (hH : Measurable (conditionalPotential b H p)) (q : TorusField (b * n)) {c : ℝ}
    (hpot : ∀ z, conditionalPotential b H p (q + z) = conditionalPotential b V v z + c) :
    conditionalLaw b H p = (conditionalLaw b V v).map (fun z => q + z) ∧
      ∀ J, IsTransfer b H p J → IsTransfer b V v (fun z => J (q + z)) := by
  have hpot' : conditionalPotential b V v = fun z => conditionalPotential b H p (q + z) + (-c) := by
    funext z
    rw [hpot]
    exact (add_neg_cancel_right _ _).symm
  have hlaw : gibbsLaw (conditionalPotential b H p) =
      (gibbsLaw (conditionalPotential b V v)).map (fun z => q + z) := by
    rw [hpot']
    exact gibbsLaw_translate_const q (-c) hH
  refine ⟨hlaw, ?_⟩
  intro J hJ
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact (hJ.contDiff x y).comp (contDiff_const.add contDiff_id)
  · intro x y
    have h := hJ.memLp x y
    rw [hlaw] at h
    exact h.comp_of_map (continuous_const.add continuous_id).aemeasurable
  · intro y z I
    rw [hpot', hsOperator_translate_const q (-c) (conditionalPotential b H p) (fun ψ I => J ψ (I 0) y)]
    exact hJ.equation y (q + z) I

end Phi44.Proofs
