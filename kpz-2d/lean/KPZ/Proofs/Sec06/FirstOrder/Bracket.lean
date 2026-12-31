module

public import KPZ.Proofs.Sec06.FirstOrder.Drift
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec08.Resolvent.BlockKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stationarity of the cross bracket

At each noise time the maximisers are unchanged by centring the height.
This permits the stationary-law substitution in the proof of Lemma 6.9.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.FirstOrder

open Foundations.HeightHeat

private theorem maximiser_shift {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (c : ℝ) (x : Plane) :
    maximiser s (h + ContinuousMap.const Plane c : Height) x = maximiser s h x := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := average_pos hs h.continuous.measurable
    (fun z => (le_abs_self _).trans (hC z)) x
  have he : smoothedHeight s (h + ContinuousMap.const Plane c : Height) x =
      smoothedHeight s h x + c := by
    simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
      ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  unfold maximiser
  congr 1
  funext z
  rw [he]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_add_right_eq_sub]

public theorem unit_pairing_comm (η : Mollifier) {l : ℝ≥0∞} {d : ℝ} (hd : 0 < d)
    (hdl : ENNReal.ofReal d ≤ l) (m n : Measure Plane) [IsProbabilityMeasure m]
    [IsProbabilityMeasure n] :
    pairing η d 1 l m n = pairing η d 1 l n m := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let w := periodize l (rescale d η.autocorr)
  have hc : Continuous w := resolvent_continuous_periodize_autocorr η hd hl
  have hb (z : Plane) : |w z| ≤ rescale d η.autocorr 0 := by
    obtain ⟨h0, h1⟩ := resolvent_periodize_autocorr_bounds η hd hl hdl z
    rwa [abs_of_nonneg h0]
  have hi : Integrable (fun p : Plane × Plane => w (p.1 - p.2)) (m.prod n) :=
    Integrable.of_bound (hc.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      _ (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hb (p.1 - p.2))
  simp only [Energy.pairing_eq_strength_mul, one_mul]
  change (∫ a, ∫ b, w (a - b) ∂n ∂m) = ∫ b, ∫ a, w (b - a) ∂m ∂n
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun a => ?_)
  change w (a - b) = w (b - a)
  rw [show b - a = -(a - b) by abel]
  exact (resolvent_periodize_autocorr_even η d l (a - b)).symm

public theorem crossBracket_stationary {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hK : Foundations.StationaryKernel.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {S r : ℝ} (hr : 0 ≤ r) (hrS : r < S) (x y : Plane) :
    (∫ h, ∫ ω, flowCrossBracket η d v ξ S x y r h ω ∂P ∂μ) =
      v * ∫ h : Height, pairing η d 1 l (maximiser (S - r) h x) (maximiser (S - r) h y) ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let s := S - r
  have hs : 0 < s := sub_pos.mpr hrS
  let G (h : Height) := pairing η d 1 l (maximiser s h x) (maximiser s h y)
  let A (p : Height × Ω) := G (flow η d v ξ 0 r p.1 p.2)
  let H := {h : Height | IsPeriodic l h}
  let Φ : Height → ℝ≥0∞ := H.indicator (fun h => ENNReal.ofReal (G h))
  have hG : Measurable G := by
    let i : Height → (ℝ × Height) × (Plane × Plane) := fun h => ((s, h), (x, y))
    have hi : Measurable i := (measurable_const.prodMk measurable_id).prodMk measurable_const
    change Measurable ((fun p : (ℝ × Height) × (Plane × Plane) =>
      pairing η d 1 l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2)) ∘ i)
    exact (Foundations.maximiserMeasurable.2.2.1 η d 1 l hd hl).comp hi
  have hf : Measurable (fun p : Height × Ω => flow η d v ξ 0 r p.1 p.2) := by
    let i : Height × Ω → (ℝ × Height) × Ω := fun p => ((r, p.1), p.2)
    have hi : Measurable i := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    simpa only [Function.comp_def, i, max_eq_right hr] using
      (Foundations.measurable_valueFlow (η := η) hd hv hdl hξ.toIsWhiteNoise).comp hi
  have hA : Measurable A := hG.comp hf
  have hΦm : Measurable Φ := hG.ennreal_ofReal.indicator (Foundations.Tools.measurableSet_isPeriodic l)
  have hΦshift (h : Height) (c : ℝ) : Φ (h + ContinuousMap.const Plane c) = Φ h := by
    have he : (h + ContinuousMap.const Plane c : Height) ∈ H ↔ h ∈ H := by
      change IsPeriodic l (⇑(h + ContinuousMap.const Plane c : Height)) ↔ IsPeriodic l h
      constructor
      · intro hh a ha z
        exact add_right_cancel (hh a ha z)
      · intro hh a ha z
        exact congrArg (· + c) (hh a ha z)
    dsimp only [Φ]
    by_cases hh : h ∈ H
    · rw [indicator_of_mem (he.mpr hh), indicator_of_mem hh]
      simp only [G, maximiser_shift hl hlt hs hh c]
    · rw [indicator_of_notMem (he.not.mpr hh), indicator_of_notMem hh]
  have hGper (h : Height) (hh : IsPeriodic l h) :
      0 ≤ G h ∧ G h ≤ rescale d η.autocorr 0 := by
    let (z : Plane) : IsProbabilityMeasure (maximiser s h z) :=
      Foundations.Value.periodicMaximiser_probability hs hl hlt hh z
    simpa only [G, one_mul] using pairing_bound η hd zero_le_one hdl (maximiser s h x) (maximiser s h y)
  have hper : ∀ᵐ p ∂μ.prod P, IsPeriodic l (flow η d v ξ 0 r p.1 p.2) := by
    refine (Measure.ae_prod_iff_ae_ae (hf (Foundations.Tools.measurableSet_isPeriodic l))).mpr ?_
    filter_upwards [hμ.2.1] with h hh
    filter_upwards [(Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).2.2.1]
      with ω hω
    exact (hω h hh.1).1
  have hAi : Integrable A (μ.prod P) := Integrable.of_bound hA.aestronglyMeasurable _ (by
    filter_upwards [hper] with p hp
    obtain ⟨h0, hb⟩ := hGper _ hp
    change ‖G (flow η d v ξ 0 r p.1 p.2)‖ ≤ _
    rwa [Real.norm_of_nonneg h0])
  have hGi : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable _ (by
    filter_upwards [hμ.2.1] with h hh
    obtain ⟨h0, hb⟩ := hGper h hh.1
    rwa [Real.norm_of_nonneg h0])
  have heq : (∫ p, A p ∂μ.prod P) = ∫ h, G h ∂μ := by
    have hstat := hK η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 r hr Φ hΦm hΦshift
    have hprod : (∫⁻ p, Φ (flow η d v ξ 0 r p.1 p.2) ∂μ.prod P) = ∫⁻ h, Φ h ∂μ := by
      exact (lintegral_prod _ (hΦm.comp hf).aemeasurable).trans hstat
    have ea : (fun p => ENNReal.ofReal (A p)) =ᵐ[μ.prod P]
        fun p : Height × Ω => Φ (flow η d v ξ 0 r p.1 p.2) := by
      filter_upwards [hper] with p hp
      exact (indicator_of_mem (show flow η d v ξ 0 r p.1 p.2 ∈ H from hp) (fun u => ENNReal.ofReal (G u))).symm
    have eg : (fun h => ENNReal.ofReal (G h)) =ᵐ[μ] Φ := by
      filter_upwards [hμ.2.1] with h hh
      exact (indicator_of_mem (show h ∈ H from hh.1) (fun u => ENNReal.ofReal (G u))).symm
    have ha0 : ∀ᵐ p ∂μ.prod P, 0 ≤ A p := hper.mono fun _ hp => (hGper _ hp).1
    have hg0 : ∀ᵐ h ∂μ, 0 ≤ G h := hμ.2.1.mono fun h hh => (hGper h hh.1).1
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae ha0) (integral_nonneg_of_ae hg0)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hAi ha0, ofReal_integral_eq_lintegral_ofReal hGi hg0,
      lintegral_congr_ae ea, lintegral_congr_ae eg]
    exact hprod
  have hflowEq : (fun p : Height × Ω => flowCrossBracket η d v ξ S x y r p.1 p.2) =ᵐ[μ.prod P]
      fun p => v * A p := by
    filter_upwards [hper] with p hp
    let g := flow η d v ξ 0 r p.1 p.2
    let (z : Plane) : IsProbabilityMeasure (maximiser s g z) :=
      Foundations.Value.periodicMaximiser_probability hs hl hlt hp z
    have hscale (m n : Measure Plane) : pairing η d v l m n = v * pairing η d 1 l m n := by
      simp only [Energy.pairing_eq_strength_mul, one_mul]
    unfold flowCrossBracket
    rw [max_eq_right hr]
    change (pairing η d v l (maximiser s g x) (maximiser s g y) +
      pairing η d v l (maximiser s g y) (maximiser s g x)) / 2 = v * G g
    rw [hscale, hscale, unit_pairing_comm η hd hdl (maximiser s g y) (maximiser s g x)]
    dsimp only [G]
    ring
  have hi := (hAi.const_mul v).congr hflowEq.symm
  change (∫ h, ∫ ω, (fun p : Height × Ω => flowCrossBracket η d v ξ S x y r p.1 p.2) (h, ω) ∂P ∂μ) =
    v * ∫ h, G h ∂μ
  rw [← integral_prod _ hi, integral_congr_ae hflowEq, integral_const_mul, heq]

end KPZ.FirstOrder
