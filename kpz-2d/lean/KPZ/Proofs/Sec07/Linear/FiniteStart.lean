module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.NoiseCancellation
import KPZ.Proofs.Closed.FoundationsFlowMild
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Flow.Adapted.GaussianMoments

/-! The centred start and the common-noise increment in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

theorem flow_from_centered_start (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hH : IsStationarySolution η d v ξ P H)
    {s q : ℝ} (hsq : s < q) :
    ∀ᵐ ω ∂P, flow η d v ξ s q (center l (H s ω)) ω =
      H q ω + ContinuousMap.const Plane (-cellMean l (H s ω)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hp := StationaryProof.flow_periodic_of_center_law hl hlt (hH.law s)
    (hH.measurable s) rfl
  have hb := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s q hsq.le).2.2.1
  filter_upwards [hp, hb, hH.flow s q hsq] with ω hpω hbω hh
  have he : center l (H s ω) = H s ω + ContinuousMap.const Plane (-cellMean l (H s ω)) := by
    ext x
    exact sub_eq_add_neg _ _
  rw [he, (hbω _ hpω).2.1, ← hh]

theorem finite_mild_common_noise (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Plane) :
    let U := fun q ω => flow η d v ξ s q (center l (H s ω)) ω
    let L := stationaryHeatHeight η d 1 ξ
    let D := fun q ω z => U q ω z - Real.sqrt v * L q ω z
    let drift := fun ω z => ∫ q in r..t, ∫ w, heatKernel (t-q) (z-w) *
      (‖fderiv ℝ (U q ω) w‖ ^ 2 - pairPotential η d v 0)
    ∀ᵐ ω ∂P, D t ω x - D t ω y =
      (heatFlow (t-r) (U r ω) x - Real.sqrt v * heatFlow (t-r) (L r ω) x) -
      (heatFlow (t-r) (U r ω) y - Real.sqrt v * heatFlow (t-r) (L r ω) y) +
      (drift ω x - drift ω y) / 2 := by
  intro U L D drift
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  let h (ω : Ω) := center l (H s ω)
  have hm : Measurable h := (StationaryProof.measurable_center hl₀ hlt).comp (hH.measurable s)
  have hp := (StationaryProof.start_support hl₀ hlt (hH.law s) hm rfl).mono fun _ h => h.1
  obtain ⟨g, hg, he⟩ := flowMild η d v l hd hv hdl hlt Ω P ξ hξ s r t hsr hrt h hm hp
    (Pullback.past_indep hξ (hH.past s))
  obtain ⟨_, _, hlin⟩ := stationaryHeatConvolution η d l hd hd₁ hl hlt 1 one_pos 0 1 le_rfl
  obtain ⟨fx, _, hfx⟩ := (hlin Ω P ξ hξ).2.2 t x
  obtain ⟨fy, _, hfy⟩ := (hlin Ω P ξ hξ).2.2 t y
  let ax := restrictTest (Icc r t ×ˢ univ) (fx.toLp _)
  let ay := restrictTest (Icc r t ×ˢ univ) (fy.toLp _)
  have hs : g x - g y = Real.sqrt v • (ax - ay) :=
    noise_test_difference η d v l x y (hg x) (hg y) fx fy
  have hz : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
    filter_upwards [hξ.toIsWhiteNoise.ae_eval_smul_add 1 0 0] with ω hω
    rw [smul_zero, add_zero, one_mul] at hω
    linarith
  filter_upwards [he, hfx r hrt, hfy r hrt, Adapted.ae_eval_sub hξ.toIsWhiteNoise (g x) (g y),
    Adapted.ae_eval_sub hξ.toIsWhiteNoise ax ay,
    hξ.toIsWhiteNoise.ae_eval_smul_add (Real.sqrt v) (ax - ay) 0, hz] with
    ω hf hx hy hdg hda hscale hzero
  rw [add_zero, hzero, add_zero] at hscale
  have hnoise : ξ (g x) ω - ξ (g y) ω = Real.sqrt v * (ξ ax ω - ξ ay ω) := by
    rw [hdg, hs, hscale, hda]
  have hUx := hf x
  have hUy := hf y
  have hτ : 0 < t-r := sub_pos.mpr hrt
  rw [← heatFlow_change_variables hτ] at hUx hUy
  change L t ω x - heatFlow (1 * (t-r)) (L r ω) x = ξ ax ω at hx
  change L t ω y - heatFlow (1 * (t-r)) (L r ω) y = ξ ay ω at hy
  rw [one_mul] at hx hy
  change U t ω x = heatFlow (t-r) (U r ω) x + drift ω x / 2 + ξ (g x) ω at hUx
  change U t ω y = heatFlow (t-r) (U r ω) y + drift ω y / 2 + ξ (g y) ω at hUy
  change U t ω x - Real.sqrt v * L t ω x - (U t ω y - Real.sqrt v * L t ω y) = _
  rw [hUx, hUy]
  linear_combination hnoise - Real.sqrt v * hx + Real.sqrt v * hy

end KPZ.LinearExpansion
