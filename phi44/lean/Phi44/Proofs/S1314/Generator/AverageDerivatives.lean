module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-! Differentiating a twice continuously differentiable family with an integrable
local bound for its values and first two derivatives. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Phi44.Proofs.Generator

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace Ω]

omit [FiniteDimensional ℝ E] in
private theorem measurable_directional [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : E → Ω → F} (hm : ∀ x, Measurable (f x))
    (hf : ∀ w, Differentiable ℝ (f · w)) (x u : E) :
    Measurable (fun w => fderiv ℝ (f · w) x u) := by
  let a (n : ℕ) := (1 : ℝ) / (n + 1)
  have ht : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < a n by unfold a; positivity⟩
  let g (n : ℕ) (w : Ω) := (a n)⁻¹ • (f (x + a n • u) w - f x w)
  refine measurable_of_tendsto_metrizable (f := g) (fun n =>
    measurable_const.smul ((hm _).sub (hm _))) (tendsto_pi_nhds.2 fun w => ?_)
  have ha : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hdf : HasFDerivAt (f · w) (fderiv ℝ (f · w) x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using (hf w x).hasFDerivAt
  have hd := hdf.comp_hasDerivAt (0 : ℝ) ha
  have hd' : HasDerivAt (fun t : ℝ => f (x + t • u) w) (fderiv ℝ (f · w) x u) 0 := by
    exact hd
  have H := hd'.tendsto_slope_zero_right.comp ht
  exact H.congr (fun n => by simp only [Function.comp_apply, g, zero_add, zero_smul, add_zero])

/-- Derivatives of measurable families of differentiable functions are measurable
in the parameter. -/
public theorem measurable_parameter_fderiv [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : E → Ω → F} (hm : ∀ x, Measurable (f x))
    (hf : ∀ w, Differentiable ℝ (f · w)) (x : E) :
    Measurable (fun w => fderiv ℝ (f · w) x) := by
  classical
  let e := Module.finBasis ℝ E
  let A (i : Fin (Module.finrank ℝ E)) := (e.coord i).toContinuousLinearMap
  have he (L : E →L[ℝ] F) :
      L = ∑ i, (A i).smulRight (L (e i)) := by
    ext z
    rw [sum_apply]
    have hh := congrArg L (e.sum_repr z)
    simp only [map_sum, map_smul] at hh
    exact hh.symm
  have he' : (fun w => fderiv ℝ (f · w) x) = fun w =>
      ∑ i, (A i).smulRight (fderiv ℝ (f · w) x (e i)) := funext fun _ => he _
  rw [he']
  exact Finset.measurable_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E F (A i)).continuous.measurable).comp
      (measurable_directional hm hf x (e i))

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Dominated integration preserves two spatial derivatives and commutes with
both derivatives. -/
public theorem integral_contDiff_two {μ : Measure Ω} {f : E → Ω → F}
    (hm : ∀ x, Measurable (f x)) (hf : ∀ w, ContDiff ℝ 2 (f · w))
    (hb : ∀ x : E, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ᵐ w ∂μ, ∀ y ∈ Metric.ball x 1,
      ‖f y w‖ ≤ b w ∧ ‖fderiv ℝ (f · w) y‖ ≤ b w ∧
        ‖fderiv ℝ (fderiv ℝ (f · w)) y‖ ≤ b w) :
    let G (x : E) := ∫ w, f x w ∂μ
    ContDiff ℝ 2 G ∧ (∀ x, fderiv ℝ G x = ∫ w, fderiv ℝ (f · w) x ∂μ) ∧
      (∀ x, fderiv ℝ (fderiv ℝ G) x = ∫ w, fderiv ℝ (fderiv ℝ (f · w)) x ∂μ) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : PseudoMetricSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (E →L[ℝ] E →L[ℝ] F) :=
    PseudoEMetricSpace.pseudoMetrizableSpace
  let D (x : E) (w : Ω) := fderiv ℝ (f · w) x
  let D₂ (x : E) (w : Ω) := fderiv ℝ (D · w) x
  have hD (w : Ω) : ContDiff ℝ 1 (D · w) := (hf w).fderiv_right (by norm_num)
  have hmD (x : E) : Measurable (D x) :=
    measurable_parameter_fderiv hm (fun w => (hf w).differentiable (by norm_num)) x
  have hmD₂ (x : E) : Measurable (D₂ x) :=
    measurable_parameter_fderiv hmD (fun w => (hD w).differentiable (by norm_num)) x
  let G (x : E) := ∫ w, f x w ∂μ
  let G₁ (x : E) := ∫ w, D x w ∂μ
  let G₂ (x : E) := ∫ w, D₂ x w ∂μ
  have hG (x : E) : HasFDerivAt G (G₁ x) x := by
    obtain ⟨b, hbI, hb'⟩ := hb x
    have hball : x ∈ Metric.ball x (1 : ℝ) := Metric.mem_ball_self one_pos
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := f) (F' := D) (μ := μ)
      (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
      (hbI.mono' (hm x).aestronglyMeasurable (hb'.mono fun _ h => (h x hball).1))
      (hmD x).aestronglyMeasurable
      (hb'.mono fun _ h y hy => (h y hy).2.1) hbI
      (ae_of_all _ fun w y _ => ((hf w).differentiable (by norm_num) y).hasFDerivAt)
  have hG₁ (x : E) : HasFDerivAt G₁ (G₂ x) x := by
    obtain ⟨b, hbI, hb'⟩ := hb x
    have hball : x ∈ Metric.ball x (1 : ℝ) := Metric.mem_ball_self one_pos
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := D) (F' := D₂) (μ := μ)
      (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y => (hmD y).aestronglyMeasurable)
      (hbI.mono' (hmD x).aestronglyMeasurable (hb'.mono fun _ h => (h x hball).2.1))
      (hmD₂ x).aestronglyMeasurable
      (hb'.mono fun _ h y hy => (h y hy).2.2) hbI
      (ae_of_all _ fun w y _ => ((hD w).differentiable (by norm_num) y).hasFDerivAt)
  have hG₂ : Continuous G₂ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨b, hbI, hb'⟩ := hb x
    exact continuousAt_of_dominated (F := D₂) (μ := μ) (bound := b)
      (Eventually.of_forall fun y => (hmD₂ y).aestronglyMeasurable)
      (Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y hy =>
        hb'.mono fun _ h => (h y hy).2.2)
      hbI (ae_of_all _ fun w => ((hD w).continuous_fderiv (by norm_num)).continuousAt)
  have he₁ : fderiv ℝ G = G₁ := funext fun x => (hG x).fderiv
  have he₂ : fderiv ℝ G₁ = G₂ := funext fun x => (hG₁ x).fderiv
  refine ⟨?_, fun x => congrFun he₁ x, fun x => by rw [he₁, he₂]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv, he₁]
  exact ⟨fun x => (hG x).differentiableAt, by simp,
    contDiff_one_iff_fderiv.2 ⟨fun x => (hG₁ x).differentiableAt, he₂.symm ▸ hG₂⟩⟩

end Phi44.Proofs.Generator
