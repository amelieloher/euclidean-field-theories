module

public import KPZ.Proofs.Sec05.Energy.FlowStop
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Sec05.Energy.Tests
import KPZ.Proofs.Closed.FoundationsFlowBasic

/-!
# The stopped contribution to the stationary tail

Step 4 of the proof of Proposition 5.10 uses the designated-pair tensor
identity and Markov's inequality at order `q`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Energy

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

public theorem stopped_tail (h2 : StoppedEnergy.Stmt) (hK : Foundations.StationaryKernel.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hξ : IsRegularWhiteNoise l ξ P)
    {T r L : ℝ} (hT : 0 < T) (hr : 0 < r) (hrl : ENNReal.ofReal r ≤ l) (hL : 0 ≤ L)
    {q : ℕ} (hq : 1 ≤ q) :
    let b := 1 / (((q * 2 : ℕ) : ℝ) * (((q * 2 : ℕ) : ℝ) + 1))
    let bad (h : Height) := P {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω}
    let A (h : Height) := maximiser (1 + T) h 0
    ENNReal.ofReal (L ^ q) * μ {h | L < pairDensity η l r (maximiser 1 h 0)} ≤
      ENNReal.ofReal (L ^ q) * (∫⁻ h, bad h ∂μ) +
        2 * ∫⁻ h, ENNReal.ofReal (∫ Z, attractedTransfer η d v l 1 (1 + T)
          (designatedPairs η l r q) Z ∂Measure.pi (fun _ => A h)) ∂μ := by
  dsimp only
  let _ : IsProbabilityMeasure μ := hμ.1
  let b := 1 / (((q * 2 : ℕ) : ℝ) * (((q * 2 : ℕ) : ℝ) + 1))
  let bad (h : Height) := P {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω}
  let A (h : Height) := maximiser (1 + T) h 0
  let f := designatedPairs η l r q
  let Q (h : Height) := ENNReal.ofReal
    (∫ Z, attractedTransfer η d v l 1 (1 + T) f Z ∂Measure.pi (fun _ => A h))
  let c := ENNReal.ofReal (L ^ q)
  let R (h : Height) := pairDensity η l r (maximiser 1 h 0)
  let B := {h | L < R h}
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hm : Measurable R := by
    have H := (measurable_pairDensity_maximiser η hl hr).comp
      (show Measurable (fun h : Height => ((1 : ℝ), h)) from measurable_const.prodMk measurable_id)
    exact H
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm
  let φ : Height → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hB
  have hstat := lintegral_stationary_observable hK hd hv hdl hlt hμ hξ hT.le hφ
    (fun h hh k => by
      have he : R (h + ContinuousMap.const Plane k) = R h := by
        dsimp only [R]
        rw [maximiser_add_const hl hlt one_pos hh k]
      have hmem : (h + ContinuousMap.const Plane k) ∈ B ↔ h ∈ B := by
        change L < R (h + ContinuousMap.const Plane k) ↔ L < R h
        rw [he]
      change B.indicator (fun _ => (1 : ℝ≥0∞)) (h + ContinuousMap.const Plane k) =
        B.indicator (fun _ => (1 : ℝ≥0∞)) h
      by_cases H : h ∈ B
      · rw [indicator_of_mem (hmem.mpr H), indicator_of_mem H]
      · rw [indicator_of_notMem (hmem.not.mpr H), indicator_of_notMem H])
  let J (h : Height) := {ω | L < R (flow η d v ξ 0 T h ω)}
  have hF := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT.le
  have hJ (h : Height) : MeasurableSet (J h) := by
    have H := hF.1.comp (show Measurable (fun ω : Ω => (h, ω)) from
      measurable_const.prodMk measurable_id)
    exact measurableSet_lt measurable_const (hm.comp H)
  have hμB : μ B = ∫⁻ h, P (J h) ∂μ := by
    have h₁ (h : Height) : (∫⁻ ω, φ (flow η d v ξ 0 T h ω) ∂P) = P (J h) := by
      have he : (fun ω => φ (flow η d v ξ 0 T h ω)) = (J h).indicator (fun _ => 1) := by
        ext ω
        change B.indicator (fun _ => (1 : ℝ≥0∞)) (flow η d v ξ 0 T h ω) =
          (J h).indicator (fun _ => (1 : ℝ≥0∞)) ω
        have hmem : flow η d v ξ 0 T h ω ∈ B ↔ ω ∈ J h := Iff.rfl
        by_cases H : ω ∈ J h
        · rw [indicator_of_mem (hmem.mpr H), indicator_of_mem H]
        · rw [indicator_of_notMem (hmem.not.mpr H), indicator_of_notMem H]
      rw [he, lintegral_indicator (hJ h), lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul] at hstat
    simpa only [h₁] using hstat.symm
  have hpoint (h : Height) (hh : IsPeriodic l h) : c * P (J h) ≤ c * bad h + 2 * Q h := by
    let G := {ω | (∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω) < b}
    let m (ω : Ω) := maximiser 1 (flow η d v ξ 0 T h ω) 0
    have hdG : Gᶜ = {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω} := by
      ext ω
      change (¬ (∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω) < b) ↔ _
      exact not_lt
    have hsplit : P (J h) ≤ bad h + P (J h ∩ G) := by
      have he : (J h ∩ G) ∪ Gᶜ = J h ∪ Gᶜ := by
        rw [inter_union_distrib_right, union_compl_self, inter_univ]
      have hsub : J h ⊆ (J h ∩ G) ∪ Gᶜ := he ▸ subset_union_left
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hdG, add_comm]))
    have hR : Measurable (fun ω => R (flow η d v ξ 0 T h ω)) := by
      have H := hF.1.comp (show Measurable (fun ω : Ω => (h, ω)) from
        measurable_const.prodMk measurable_id)
      exact hm.comp H
    have hMarkov :
        c * P (J h ∩ G) ≤ ∫⁻ ω in G, ENNReal.ofReal (R (flow η d v ξ 0 T h ω) ^ q) ∂P := by
      let g (ω : Ω) := ENNReal.ofReal (R (flow η d v ξ 0 T h ω) ^ q)
      have hg : Measurable g := (hR.pow_const _).ennreal_ofReal
      rw [← Measure.restrict_apply (hJ h)]
      refine (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le).trans
        (mul_meas_ge_le_lintegral (μ := P.restrict G) hg c)
      intro ω hω
      have ht : L < R (flow η d v ξ 0 T h ω) := hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL ht.le _)
    have hEq : (fun ω => ENNReal.ofReal (R (flow η d v ξ 0 T h ω) ^ q)) =ᵐ[P.restrict G]
        fun ω => ENNReal.ofReal (∫ X, f X ∂Measure.pi (fun _ => m ω)) := by
      apply ae_restrict_of_ae
      filter_upwards [hF.2.2.1] with ω hω
      let _ : IsProbabilityMeasure (m ω) := probability_maximiser hl hlt one_pos (hω h hh).1 0
      exact congrArg ENNReal.ofReal (integral_designatedPairs η hl hr hrl q (m ω)).symm
    obtain ⟨hf, hfb, hf₀, hfp⟩ := designatedProperties η hl hr hrl q
    have hstop := (h2 η d v l hd hv hdl hlt Ω P ξ hξ h hh 1 T one_pos hT).1
      (q * 2) (by omega) f hf hfb hf₀ hfp
    have hgood : c * P (J h ∩ G) ≤ 2 * Q h := by
      refine hMarkov.trans ((lintegral_congr_ae hEq).le.trans ?_)
      exact hstop.trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat])
    exact (mul_le_mul_of_nonneg_left hsplit bot_le).trans
      ((mul_add _ _ _).le.trans (add_le_add le_rfl hgood))
  have hmBad : Measurable bad := measurable_bad_probability hd hv hdl hξ hT b
  change c * μ B ≤ c * (∫⁻ h, bad h ∂μ) + 2 * ∫⁻ h, Q h ∂μ
  rw [hμB, ← lintegral_const_mul' _ _ (by simp [c]), ← lintegral_const_mul _ hmBad,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    ← lintegral_add_left (hmBad.const_mul c)]
  apply lintegral_mono_ae
  filter_upwards [hμ.2.1] with h hh
  exact hpoint h hh.1

end KPZ.Energy
