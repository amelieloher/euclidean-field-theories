module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Differentiating the trial integrals

The integration variable can be merely measurable. The derivative in the spatial variable
has a locally uniform integrable majorant, as needed in Step 1 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.Trial

public theorem smooth_integral {A X : Type*} [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure A}
    {F : X → A → ℝ} {D : X → A → X →L[ℝ] ℝ}
    (hF : ∀ x, Integrable (F x) μ)
    (hD : ∀ x, AEStronglyMeasurable (D x) μ)
    (hDiff : ∀ᵐ a ∂μ, ∀ x, HasFDerivAt (fun z => F z a) (D x a) x)
    (hCont : ∀ᵐ a ∂μ, Continuous (fun x => D x a))
    (hBound : ∀ x, ∃ U ∈ 𝓝 x, ∃ b : A → ℝ, Integrable b μ ∧
      ∀ᵐ a ∂μ, ∀ z ∈ U, ‖D z a‖ ≤ b a) :
    ContDiff ℝ 1 (fun x => ∫ a, F x a ∂μ) ∧
      ∀ x, fderiv ℝ (fun x => ∫ a, F x a ∂μ) x = ∫ a, D x a ∂μ := by
  have hd (x : X) : HasFDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, D x a ∂μ) x := by
    obtain ⟨U,hU,b,hb,hbnd⟩ := hBound x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hU
      (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
      (hF x) (hD x) hbnd hb (hDiff.mono fun a ha z _ => ha z)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, hd⟩, fun x => (hd x).fderiv⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,hU,b,hb,hbnd⟩ := hBound x
  exact continuousAt_of_dominated (Eventually.of_forall hD)
    (Filter.Eventually.mono hU fun z hz => hbnd.mono fun a ha => ha z hz) hb
    (hCont.mono fun a ha => ha.continuousAt)

public theorem aeStronglyMeasurable_fderiv_param {A X : Type*} [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {μ : Measure A}
    {F : X → A → ℝ} (hF : ∀ x, Measurable (F x))
    (hd : ∀ᵐ a ∂μ, ∀ x, DifferentiableAt ℝ (fun z => F z a) x) (x : X) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fun z => F z a) x) μ := by
  classical
  let L (a : A) := fderiv ℝ (fun z => F z a) x
  have hm (v : X) : AEMeasurable (fun a => L a v) μ := by
    let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
      simpa only [δ, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hδ : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_inf.mpr ⟨hδ₀, tendsto_principal.mpr
        (Eventually.of_forall fun n => ne_of_gt (by dsimp [δ]; positivity))⟩
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n a => (δ n)⁻¹ *
      (F (x + δ n • v) a - F x a)) (fun n =>
        ((hF _).sub (hF _)).const_mul _ |>.aemeasurable) ?_
    filter_upwards [hd] with a ha
    simpa only [smul_eq_mul, Function.comp_def, L] using ((ha x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp hδ
  let b := Module.finBasis ℝ X
  have he (a : A) : L a =
      ∑ i, (L a (b i)) • (b.coord i).toContinuousLinearMap := by
    ext z
    have he := congrArg (L a) (b.sum_repr z)
    simpa only [map_sum, map_smul, smul_eq_mul, sum_apply,
      smul_apply, Module.Basis.coord_apply,
      LinearMap.coe_toContinuousLinearMap', mul_comm] using he.symm
  change AEStronglyMeasurable L μ
  rw [funext he]
  let g (i : Fin (Module.finrank ℝ X)) (a : A) :=
    (L a (b i)) • (b.coord i).toContinuousLinearMap
  have hl (i) : AEMeasurable (g i) μ :=
    (hm (b i)).smul (aemeasurable_const (b := (b.coord i).toContinuousLinearMap))
  change AEStronglyMeasurable (fun a => ∑ i, g i a) μ
  simp_rw [← Finset.sum_apply]
  exact (Finset.aemeasurable_sum Finset.univ fun i _ => hl i).aestronglyMeasurable

end KPZ.Trial
