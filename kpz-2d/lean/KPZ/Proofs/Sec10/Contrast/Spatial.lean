module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Common.HeightMoments
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import Mathlib.MeasureTheory.Group.Integral

/-! # Spatial transport under the stationary law

The marginal stationarity used in Section 10.5 follows from
translation equivariance of the flow and equality of its frozen laws.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Contrast

open Foundations

private noncomputable def translation (x : Plane) := AffineIsometryEquiv.vaddConst ℝ x

private noncomputable def translateHeight (x : Plane) (h : Height) : Height :=
  h.comp ⟨translation x, (translation x).continuous⟩

private theorem lattice_translate (l : ℝ≥0∞) (x : Plane) (y z : Plane) :
    y - z ∈ lattice l ↔ translation x y - translation x z ∈ lattice l := by
  change y - z ∈ lattice l ↔ (y + x) - (z + x) ∈ lattice l
  rw [add_sub_add_right_eq_sub]

private theorem measurable_translateHeight (x : Plane) : Measurable (translateHeight x) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem smooth_translate (b : ℝ) (h : Height) (x : Plane) :
    smoothedHeight b (translateHeight x h) 0 = smoothedHeight b h x := by
  unfold smoothedHeight
  congr 1
  rw [← integral_add_right_eq_self (fun y => heatKernel b (x - y) * Real.exp (h y)) x]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change heatKernel b (0 - y) * Real.exp (h (y + x)) =
      heatKernel b (x - (y + x)) * Real.exp (h (y + x))
    rw [show x - (y + x) = 0 - y by abel]

@[expose] public noncomputable def liftedSecondMoment (b : ℝ) (x : Plane) (h : Height) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ 2) ∂maximiser b h x

public theorem measurable_liftedSecondMoment (b : ℝ) :
    Measurable (fun p : Height × Plane => liftedSecondMoment b p.2 p.1) := by
  have hF : Measurable (fun p : (Height × Plane) × Plane =>
      smoothedHeight b p.1.1 p.1.2) :=
    maximiserMeasurable.1.comp
      ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  have he : Measurable (fun p : (Height × Plane) × Plane => p.1.1 p.2) :=
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).measurable
  let G (p : (Height × Plane) × Plane) :=
    ENNReal.ofReal (heatKernel b (p.1.2 - p.2) *
      Real.exp (p.1.1 p.2 - smoothedHeight b p.1.1 p.1.2)) *
    ENNReal.ofReal (‖p.2 - p.1.2‖ ^ 2)
  have hG : Measurable G := by
    unfold G heatKernel
    fun_prop
  convert hG.lintegral_prod_right' (ν := volume) using 1
  ext p
  rw [liftedSecondMoment, maximiser, lintegral_withDensity_eq_lintegral_mul
    _ (by unfold heatKernel; fun_prop) (by fun_prop)]
  rfl

private theorem secondMoment_translate (b : ℝ) (x : Plane) (h : Height) :
    liftedSecondMoment b 0 (translateHeight x h) = liftedSecondMoment b x h := by
  have he : Measurable fun y => h y := h.continuous.measurable
  unfold liftedSecondMoment maximiser
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold heatKernel; fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold heatKernel; fun_prop) (by fun_prop)]
  conv_rhs => rw [← lintegral_add_right_eq_self (μ := volume) _ x]
  apply lintegral_congr
  intro y
  simp only [smooth_translate]
  change ENNReal.ofReal (heatKernel b (0 - y) *
      Real.exp (h (y + x) - smoothedHeight b h x)) * ENNReal.ofReal (‖y - 0‖ ^ 2) =
    ENNReal.ofReal (heatKernel b (x - (y + x)) *
      Real.exp (h (y + x) - smoothedHeight b h x)) * ENNReal.ofReal (‖y + x - x‖ ^ 2)
  rw [show x - (y + x) = 0 - y by abel, sub_zero, add_sub_cancel_right]

public theorem secondMoment_stationary_space {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {μ : Measure Height} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) (b : ℝ) (x : Plane) :
    (∫⁻ h, liftedSecondMoment b x h ∂μ) = ∫⁻ h, liftedSecondMoment b 0 h ∂μ := by
  have hi := (stationaryInvariance η d v l hd hv hdl hlt μ hμ).2
    (translation x) (lattice_translate l x)
  change μ.map (translateHeight x) = μ at hi
  simp_rw [← secondMoment_translate b x]
  have hp : Measurable (fun h : Height => (h, (0 : Plane))) :=
    measurable_id.prodMk measurable_const
  have hm := Measurable.comp (measurable_liftedSecondMoment b) hp
  change Measurable (fun h : Height => liftedSecondMoment b 0 h) at hm
  have hh := lintegral_map (μ := μ) hm (measurable_translateHeight x)
  rw [hi] at hh
  exact hh.symm

private theorem frozen_law {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hζ : IsRegularWhiteNoise l ζ P)
    (ht : 0 ≤ t) {h : Height} (hh : IsPeriodic l h) :
    P.map (fun ω => flow η d v ξ 0 t h ω) = P.map (fun ω => flow η d v ζ 0 t h ω) := by
  have hconst : MeasurableSpace.comap (fun _ : Ω => h) inferInstance = ⊥ :=
    MeasurableSpace.comap_const h
  have H := flowLaw η d v l hd hv hdl hlt Ω P ξ hξ Ω P ζ hζ 0 0
    (fun _ => h) (fun _ => h) measurable_const measurable_const rfl
    (ae_of_all _ fun _ => hh) (hconst ▸ indep_bot_left _) (hconst ▸ indep_bot_left _) 1
    (fun _ => t) (fun _ => ht)
  let F : Height × (Fin 1 → Height) → Height := fun q => q.2 0
  have hF : Measurable F := (measurable_pi_apply 0).comp measurable_snd
  have hξ' := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht
    (hH := measurable_const (a := h))
  have hζ' := StationaryProof.measurable_random_flow (η := η) hd hv hdl hζ ht
    (hH := measurable_const (a := h))
  simp only [zero_add] at H
  have h := congrArg (Measure.map F) H
  rw [Measure.map_map hF (measurable_const.prodMk (Measurable.of_eval fun _ => hξ')),
    Measure.map_map hF (measurable_const.prodMk (Measurable.of_eval fun _ => hζ'))] at h
  exact h

private theorem measurable_frozen_variance {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E × Ω → ℝ} (hF : Measurable F) :
    Measurable (fun h => Var[fun ω => F (h, ω); P]) := by
  have hm := hF.stronglyMeasurable.integral_prod_right' (ν := P)
  have hg : Measurable (fun q : E × Ω => (F q - (∫ ω, F (q.1, ω) ∂P)) ^ 2) :=
    (hF.sub (hm.measurable.comp measurable_fst)).pow_const 2
  have he (h : E) := variance_eq_integral (hF.comp
    (measurable_const.prodMk measurable_id) |>.aemeasurable : AEMeasurable (fun ω => F (h, ω)) P)
  convert (hg.stronglyMeasurable.integral_prod_right' (ν := P)).measurable using 1
  funext h
  exact he h

public theorem stationary_variance_translate {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 ≤ t) (x : Plane) :
    stationaryMeanCovariance η d v μ P ξ t b x x =
      stationaryMeanCovariance η d v μ P ξ t b 0 0 := by
  let e := translation x
  have he := lattice_translate l x
  let S : ℝ × Plane → ℝ × Plane := fun p => (p.1, torusRep l (e p.2))
  obtain ⟨hS, hmap, _⟩ := torusIsometry η d v l hd hv hdl hlt e he
  have hmap' : (spaceTimeMeasure l).map S =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by simpa using hmap
  let ζ := mapNoise (l' := l) S 1 ξ
  have hζ := (mapNoise_isWhiteNoise l l S 1 hS one_ne_zero hmap'
    Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.1 e he
  have hi := (stationaryInvariance η d v l hd hv hdl hlt μ hμ).2 e he
  let F (z : Plane) (h : Height) (ω : Ω) := smoothedHeight b (flow η d v ξ 0 t h ω) z
  have hF (z : Plane) : Measurable (fun q : Height × Ω => F z q.1 q.2) :=
    (measurable_smooth_at b z).comp (StationaryProof.measurable_flow hd hv hdl hξ ht)
  have htF (h : Height) (hh : IsPeriodic l h) :
      Var[F x h; P] = Var[F 0 (translateHeight x h); P] := by
    let G (ω : Ω) := flow η d v ζ 0 t h ω
    let K (ω : Ω) := flow η d v ξ 0 t h ω
    have hg : Measurable G :=
      StationaryProof.measurable_random_flow hd hv hdl hζ ht measurable_const
    have hk : Measurable K :=
      StationaryProof.measurable_random_flow hd hv hdl hξ ht measurable_const
    have hV : Var[(fun g : Height => smoothedHeight b g x) ∘ K; P] =
        Var[(fun g : Height => smoothedHeight b g x) ∘ G; P] := by
      rw [← variance_map (measurable_smooth_at b x).aemeasurable hk.aemeasurable,
        ← variance_map (measurable_smooth_at b x).aemeasurable hg.aemeasurable,
        frozen_law (η := η) hd hv hdl hlt hξ hζ ht hh]
    refine hV.trans (variance_congr ?_)
    filter_upwards [htr] with ω hw
    have hh' : translateHeight x (G ω) = flow η d v ξ 0 t (translateHeight x h) ω :=
      hw h hh
    change smoothedHeight b (G ω) x =
      smoothedHeight b (flow η d v ξ 0 t (translateHeight x h) ω) 0
    rw [← hh', smooth_translate]
  change (∫ h, cov[F x h, F x h; P] ∂μ) = ∫ h, cov[F 0 h, F 0 h; P] ∂μ
  have hcov (z : Plane) (h : Height) : cov[F z h, F z h; P] = Var[F z h; P] :=
    covariance_self ((hF z).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hcov]
  calc
    _ = ∫ h, Var[F 0 (translateHeight x h); P] ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ.2.1] with h hh using htF h hh.1
    _ = _ := by
      rw [← integral_map (measurable_translateHeight x).aemeasurable
        (measurable_frozen_variance (hF 0)).aestronglyMeasurable]
      exact congrArg (fun m => ∫ h, Var[F 0 h; P] ∂m) hi

end KPZ.Contrast
