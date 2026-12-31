module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Defs.ValueAlong
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Maps.CameronMartin
import KPZ.Proofs.Foundations.Monotone.Representation
import KPZ.Proofs.Sec08.Association
import KPZ.Proofs.Common.Localisation

/-! # Association of the smoothed future heights

Apply Gaussian association at each fixed periodic initial height
(the proof of Proposition 10.8), then integrate over the stationary law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Contrast

open Foundations

variable {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
public theorem flow_at_zero (h : Height) (ω : Ω) : flow η d v ξ 0 0 h ω = h := by
  have he : evolve η d v ξ 0 0 h ω = (h : Plane → ℝ) := by
    funext y
    simp [evolve]
  rw [flow, he]
  exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))

private theorem future_nondec (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (ht : 0 < t) (hb : 0 < b)
    {h : Height} (hh : IsPeriodic l h) (y : Plane) :
    IsNondecreasingInNoise ξ P (fun ω => smoothedHeight b (flow η d v ξ 0 t h ω) y) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hbh := (heightBasics l hl hlt).2.2.2.2.1 h hh
  let ν := (maximiser (t + b) h y).prod (Measure.dirac y)
  let : IsProbabilityMeasure (maximiser (t + b) h y) :=
    (smoothedHeightCalculus h hbh.1 (t + b) (by linarith)).1 y
  let κ := Kernel.const Unit ν
  obtain ⟨e, φ, _, hφ, hmono, hae⟩ :=
    pathMassRepresentation η d v l hd hv hdl (Icc 0 t) 0 (t + b) (by linarith)
      measurableSet_Icc (Metric.isBounded_Icc _ _) Unit κ 1 measurable_const
  have hsub : Icc (0 : ℝ) t ∩ Icc 0 (t + b) = Icc 0 t :=
    inter_eq_left.mpr (Icc_subset_Icc_right (by linarith))
  have heq {Q : Measure Ω} [IsProbabilityMeasure Q] {ζ : NoiseSpace l → Ω → ℝ}
      (hζ : IsRegularWhiteNoise l ζ Q) :
      ∀ᵐ ω ∂Q, φ ((), fun k => ζ (e k) ω) =
        ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ζ 0 t h ω) y -
          smoothedHeight (t + b) h y)) := by
    have hrep := hae Ω Q ζ hζ (fun _ => ()) measurable_const
    filter_upwards [hrep, KPZ.future_mass_eq_exp (η := η) hd hv hdl hlt hζ ht hb y] with ω hr hm
    rw [← hr]
    simp only [Pi.one_apply, one_mul, hsub, κ, Kernel.const_apply, ν]
    rw [Measure.prod_dirac]
    exact ((MeasurableEmbedding.id.prodMk_right y).lintegral_map
      (fun p : Plane × Plane => ∫⁻ X, ENNReal.ofReal (weight η d v ζ (Icc 0 t) X ω)
        ∂bridge 0 (t + b) p.1 p.2)).trans (hm h hh)
  let ψ (c : ℕ → ℝ) := Real.log (φ ((), c)).toReal + smoothedHeight (t + b) h y
  refine ⟨e, ψ, ((Real.measurable_log.comp ENNReal.measurable_toReal).comp
    (hφ.comp (measurable_const.prodMk measurable_id))).add_const _, ?_, ?_⟩
  · filter_upwards [heq hξ] with ω hw
    simp only [ψ, hw, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, sub_add_cancel]
  · intro f hf
    let Q := Maps.cmMeasure ξ P f
    have hζ := Maps.isRegularWhiteNoise_shift hξ f
    let : IsProbabilityMeasure Q := hζ.isGaussianProcess.isProbabilityMeasure
    have hPQ : P ≪ Q :=
      withDensity_absolutelyContinuous'
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((hξ.measurable_uncurry.of_uncurry_left (x := f)).neg.sub_const _))).aemeasurable
        (ae_of_all _ fun _ => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
    filter_upwards [heq hξ, hPQ.ae_le (heq hζ)] with ω hw hs
    have hle := hmono () (fun k => ξ (e k) ω) f hf
    change φ ((), fun k => ξ (e k) ω) ≤
      φ ((), fun k => shiftNoise ξ f (e k) ω) at hle
    rw [hw, hs] at hle
    dsimp only [ψ]
    change Real.log (φ ((), fun k => ξ (e k) ω)).toReal + _ ≤
      Real.log (φ ((), fun k => shiftNoise ξ f (e k) ω)).toReal + _
    rw [hw, hs, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, Real.log_exp]
    exact add_le_add_left (Real.exp_le_exp.mp
      ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hle)) _

public theorem stationary_covariance_nonneg {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (ht : 0 ≤ t) (hb : 0 < b) (x y : Plane)
    (hx : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x) 2
      (μ.prod P))
    (hy : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) y) 2
      (μ.prod P)) :
    0 ≤ stationaryMeanCovariance η d v μ P ξ t b x y := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  rcases ht.eq_or_lt with he | ht
  · subst t
    simp only [stationaryMeanCovariance, flow_at_zero, covariance_const_left, integral_zero, le_refl]
  let : IsProbabilityMeasure μ := hμ.1
  unfold stationaryMeanCovariance
  apply integral_nonneg_of_ae
  filter_upwards [hμ.2.1, KPZ.memLp_two_fiber hx, KPZ.memLp_two_fiber hy] with h hh hxh hyh
  change 0 ≤ cov[_, _; P]
  rw [covariance_eq_sub hxh hyh, sub_nonneg]
  exact association_partI l hl Ω P ξ hξ _ _ (future_nondec hd hv hdl hlt hξ ht hb hh.1 x)
    (future_nondec hd hv hdl hlt hξ ht hb hh.1 y) (.inl ⟨hxh, hyh⟩)

end KPZ.Contrast
