module

import KPZ.Proofs.Foundations.Splice
public import KPZ.Proofs.Sec10.Spread.Approximation
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import Mathlib.Probability.Independence.Integration
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Product starts and scale estimates for the stationary spread proof. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Spread

open Foundations

public theorem growth_one_le (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (s : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ s :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

public theorem growth_linear (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        ∀ d v, TwoSidedWindow Cw d v → ∀ S T : ℝ, 2 ≤ S → S ≤ T →
          twoEndedGrowthSize η d v P ξ T ≤ G * (T / S) * twoEndedGrowthSize η d v P ξ S ∧
          growthRadius η d v P ξ T ≤ G * (T / S) * growthRadius η d v P ξ S := by
  obtain ⟨β, C, hβ, h⟩ := growthUpperBound η Cw hCw
  let G := max 1 C
  have hG : 1 ≤ G := le_max_left _ _
  refine ⟨G, hG, ?_⟩
  intro Ω _ P _ ξ hξ d v hw S T hS hST
  have hS0 : 0 < S := by linarith
  have hb : 1 ≤ T / S := (one_le_div hS0).2 hST
  have ha : 0 < twoEndedGrowthSize η d v P ξ S :=
    zero_lt_one.trans_le (growth_one_le η d v P ξ S)
  have he := h Ω P ξ hξ d v hw S T hS hST
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((div_nonneg (zero_le_one.trans (growth_one_le η d v P ξ T)) ha.le).trans he)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)
  have hbound : twoEndedGrowthSize η d v P ξ T ≤ G * (T / S) *
      twoEndedGrowthSize η d v P ξ S := by
    refine (div_le_iff₀ ha).1 (he.trans ?_)
    have hr : (T / S) ^ β ≤ (T / S) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    rw [Real.rpow_one] at hr
    exact mul_le_mul (le_max_right _ _) hr (Real.rpow_nonneg (by positivity) _) (by linarith)
  refine ⟨hbound, ?_⟩
  unfold growthRadius
  have hn : 0 ≤ G * (T / S) := by positivity
  apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have heq : T * (G * (T / S) * twoEndedGrowthSize η d v P ξ S) =
      (G * (T / S)) ^ 2 * (S * twoEndedGrowthSize η d v P ξ S) / G := by
    field_simp [hS0.ne', (zero_lt_one.trans_le hG).ne']
  exact (mul_le_mul_of_nonneg_left hbound (hS0.le.trans hST)).trans
    (heq.le.trans (div_le_self (by positivity) hG))

public theorem radius_ge_one (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ growthRadius η d v P ξ t := by
  unfold growthRadius
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le ht (growth_one_le η d v P ξ t))

public theorem noise_projection_le {l : ℝ≥0∞} {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (f : V → Ω) (S : Set (ℝ × Plane)) :
    noiseSigma (fun u x => ξ u (f x)) S ≤ (inferInstance : MeasurableSpace Ω).comap f := by
  have h : noiseSigma (fun u x => ξ u (f x)) S = (noiseSigma ξ S).comap f := by
    simp only [noiseSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [h]
  exact MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ)

public theorem flow_at_zero {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ 0 0 h ω = h := by
  unfold flow
  have he : evolve η d v ξ 0 0 h ω = h := by funext x; simp [evolve]
  rw [he]
  exact ContinuousMap.coe_injective (toHeight_of_continuous h.continuous)

public theorem abs_integral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hi : MemLp f 1 P)
    (hb : eLpNorm f 1 P ≤ ENNReal.ofReal M) :
    Integrable f P ∧ ∫ ω, |f ω| ∂P ≤ M := by
  have hfi := memLp_one_iff_integrable.mp hi
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff hM).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable] at hb
  simpa only [← ofReal_norm, Real.norm_eq_abs] using hb

public theorem stationary_increment_law {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (z : Plane) :
    let V := fun q : Height × Ω => flow η d v ξ 0 t q.1 q.2
    let J := fun h : Height => |smoothedHeight 1 h 0 - smoothedHeight 1 h z|
    (μ.prod P).map (J ∘ V) = μ.map J := by
  dsimp only
  let ξ' : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hξ' := hξ.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := P))
  have hind : Indep (MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance)
      (noiseSigma ξ' (Ici 0 ×ˢ univ)) (μ.prod P) :=
    indep_of_indep_of_le_right
      ((IndepFun_iff_Indep _ _ _).1 (show IndepFun (Prod.fst : Height × Ω → Height)
        Prod.snd (μ.prod P) from indepFun_prod (X := id) (Y := id) measurable_id measurable_id))
      (noise_projection_le hξ.toIsWhiteNoise Prod.snd _)
  have hc := hμ.2.2 _ _ ξ' hξ' Prod.fst measurable_fst
    (measurePreserving_fst (μ := μ) (ν := P)).map_eq hind t ht
  let V (q : Height × Ω) := flow η d v ξ 0 t q.1 q.2
  let J (h : Height) := |smoothedHeight 1 h 0 - smoothedHeight 1 h z|
  have hm : Measurable J := continuous_abs.measurable.comp
    ((measurable_smooth measurable_id 1 0).sub (measurable_smooth measurable_id 1 z))
  have hV : Measurable V := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hme : Measurable (fun q => center l (V q)) := (StationaryProof.measurable_center hl hlt).comp hV
  have hper := (flowBasic η d v l hd hv hdl hlt _ _ ξ' hξ' 0 t ht.le).2.2.1
  have he : (J ∘ V) =ᵐ[μ.prod P] (J ∘ fun q => center l (V q)) := by
    filter_upwards [hper, (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae
      (hμ.2.1.mono fun _ h => h.1)] with q hq hq'
    have hVp : IsPeriodic l (V q) := (hq q.1 hq').1
    obtain ⟨D, hD⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V q) hVp
    have hshift (y : Plane) : smoothedHeight 1 (center l (V q)) y =
        smoothedHeight 1 (V q) y - cellMean l (V q) := by
      have hp := HeightHeat.average_pos (by norm_num : (0 : ℝ) < 1) (V q).continuous.measurable
        (fun x => (le_abs_self _).trans (hD x)) y
      unfold smoothedHeight
      simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.exp_sub,
        ← mul_div_assoc, integral_div, Real.log_div hp.ne' (Real.exp_ne_zero _), Real.log_exp]
    change J (V q) = J (center l (V q))
    unfold J
    rw [hshift, hshift, sub_sub_sub_cancel_right]
  rw [Measure.map_congr he, ← Measure.map_map hm hme]
  exact congrArg (Measure.map J) hc

end KPZ.Spread
