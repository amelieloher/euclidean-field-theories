module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.FiniteDrift
import KPZ.Proofs.Sec07.Linear.PastLimit
import KPZ.Proofs.Sec07.Linear.StationaryData
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Foundations.Flow.Stationary.SmoothMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Pullback.Heights

/-! The centred stationary mild identity in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.LinearExpansion

open Foundations

private theorem eq_of_differences {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f g : Height} (hf : cellMean l f = 0) (hg : cellMean l g = 0)
    (h : ∀ x, f x - f 0 = g x - g 0) :
    f = g := by
  let c := f 0 - g 0
  have he : f - g = ContinuousMap.const Plane c := by
    ext x
    change f x - g x = c
    dsimp only [c]
    linarith only [h x]
  have hc : c = 0 := by
    have hm := congrArg (fun F : Height => cellMean l F) he
    change cellMean l ((f : Plane → ℝ) - (g : Plane → ℝ)) = _ at hm
    rw [Pullback.mean_sub hl hlt, hf, hg, sub_zero, Pullback.mean_const hl hlt] at hm
    exact hm.symm
  exact sub_eq_zero.mp (he.trans (congrArg (ContinuousMap.const Plane) hc))

theorem centered_version_data (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {H V : ℝ → Ω → Height}
    (hH : IsStationarySolution η d v ξ P H)
    (hV : ∀ t, ∀ᵐ ω ∂P, V t ω = center l (H t ω)) :
    (∀ t, ∀ᵐ ω ∂P, IsPeriodic l (V t ω) ∧ cellMean l (V t ω) = 0 ∧
        ContDiff ℝ (⊤ : ℕ∞) (V t ω)) ∧
    ∀ j (p : ℝ), 1 ≤ p → ∃ B : ℝ, 0 < B ∧ ∀ t,
      AEMeasurable (fun ω => spatialCnNorm j (V t ω)) P ∧
      eLpNorm (fun ω => spatialCnNorm j (V t ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  let W (t : ℝ) (ω : Ω) := center l (H t ω)
  have hW (t : ℝ) : Measurable (W t) :=
    (StationaryProof.measurable_center hl₀ hlt).comp (hH.measurable t)
  constructor
  · intro t
    obtain ⟨_, hC⟩ := stationaryMoments η d l hd hdl hlt 0 1 1 le_rfl
    have hs := (ae_map_iff (hW t).aemeasurable StationaryProof.measurableSet_smooth).mp
      (hC v hv hv₁ _ (hH.law t)).1
    filter_upwards [StationaryProof.start_support hl₀ hlt (hH.law t) (hW t) rfl, hs, hV t]
      with ω hp hsω he
    rw [he]
    exact ⟨hp.1, hp.2, hsω⟩
  · intro j p hp
    obtain ⟨B, hB, hbound⟩ := stationary_norm_bound η hd hdl hlt j hp
    refine ⟨B, hB, fun t => ?_⟩
    obtain ⟨_, hm, hb⟩ := hbound v hv hv₁ _ (hH.law t)
    have hnorm : (fun ω => spatialCnNorm j (V t ω)) =ᵐ[P]
        (fun ω => spatialCnNorm j (W t ω)) := (hV t).mono fun _ he => congrArg (fun F : Height => spatialCnNorm j F) he
    refine ⟨(hm.comp_measurable (hW t)).congr hnorm.symm, ?_⟩
    refine (eLpNorm_congr_ae hnorm).trans_le ?_
    exact (eLpNorm_map_measure hm.aestronglyMeasurable (hW t).aemeasurable).symm.trans_le hb

private theorem past_drift_tendsto {t : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Iio t)) :
    Tendsto (fun n : ℕ => ∫ q in Ioo (t - ((n : ℝ)+1)) t, f q) atTop
      (𝓝 (∫ q in Iio t, f q)) := by
  let s (n : ℕ) := Ioo (t - ((n : ℝ)+1)) t
  have hmono : Monotone s := by
    intro m n hmn q hq
    exact ⟨lt_of_le_of_lt (by gcongr) hq.1, hq.2⟩
  have hs : ⋃ n, s n = Iio t := by
    ext q
    simp only [mem_iUnion, mem_Ioo, mem_Iio, s]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => by
      obtain ⟨n, hn⟩ := exists_nat_gt (t-q)
      exact ⟨n, by linarith, h⟩⟩
  have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure ℝ))
    (s := s) (fun _ => measurableSet_Ioo) hmono (hs ▸ hf)
  rwa [hs] at h

theorem stationary_mild_past {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    {η : Mollifier} {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {H V : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H)
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ t, ∀ᵐ ω ∂P, V t ω = center l (H t ω)) (t : ℝ) :
    let L := stationaryHeatHeight η d 1 ξ
    ∀ᵐ ω ∂P, ∀ x, V t ω x - Real.sqrt v * L t ω x =
      centeredHeatDuhamel l (fun s => V s ω) (fun s => V s ω) t x := by
  intro L
  let r (n : ℕ) := t - ((n : ℝ)+1)
  have hr (n : ℕ) : r n < t := by dsimp only [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let Q (ω : Ω) := centeredHeatDuhamel l (fun s => V s ω) (fun s => V s ω) t
  obtain ⟨hVreg, hVb⟩ := centered_version_data η hd hd₁ hv hv₁ hl hlt hH hV
  obtain ⟨B₀, _, hB₀⟩ := hVb 0 1 le_rfl
  obtain ⟨B₁, hB₁, hBV⟩ := hVb 1 2 (by norm_num)
  obtain ⟨_, _, hlin⟩ := stationaryHeatConvolution η d l hd hd₁ hl hlt 1 one_pos 0 1 le_rfl
  obtain ⟨_, hLreg, _⟩ := hlin Ω P ξ hξ
  obtain ⟨_, _, _, _, _, hduh⟩ := centeredHeatDuhamelMemLp l hl hlt 0 1 le_rfl
  obtain ⟨hI, _, hQ, _, _⟩ := hduh Ω P V V hVm hVm
    (fun s => (hVreg s).mono fun _ h => ⟨h.1, h.1,
      h.2.2.of_le (WithTop.coe_le_coe.mpr le_top), h.2.2.of_le (WithTop.coe_le_coe.mpr le_top)⟩)
    B₁ B₁ hB₁.le hB₁.le (by simpa only [mul_one] using fun s => (hBV s).2)
    (by simpa only [mul_one] using fun s => (hBV s).2) t
  have hi (x : Plane) : ∀ᵐ ω ∂P, IntegrableOn (fun q =>
      HeatDuhamel.source l (t-q) (V q ω) (V q ω) x) (Iio t) := hI x
  have hVl := old_heat_tendsto_zero hl hlt (U := fun n => V (r n)) (B := B₀)
    (fun n => (hVreg (r n)).mono fun _ h => ⟨h.1, h.2.1⟩)
    (fun n => (hB₀ (r n)).1) (by simpa only [ENNReal.ofReal_one] using fun n => (hB₀ (r n)).2)
  have hLl := old_heat_tendsto_zero hl hlt (U := fun n => L (r n))
    (fun n => (hLreg (r n)).1.mono fun _ h => ⟨h.1, h.2.1⟩)
    (fun n => (hLreg (r n)).2.1) (by simpa only [ENNReal.ofReal_one] using fun n => (hLreg (r n)).2.2)
  have heach (x : Plane) : ∀ᵐ ω ∂P,
      V t ω x - Real.sqrt v * L t ω x - (V t ω 0 - Real.sqrt v * L t ω 0) =
        Q ω x - Q ω 0 := by
    have hfin (n : ℕ) := finite_centered_difference hd hd₁ hv hl hlt hξ hH hVm hV
      (sub_lt_self (r n) zero_lt_one) (hr n) x 0 hi
    filter_upwards [ae_all_iff.2 hfin, hVl, hLl, hi x, hi 0] with ω hh hVω hLω hIx hI₀
    let T (n : ℕ) (z : Plane) :=
      heatFlow ((n : ℝ)+1) (V (r n) ω) z -
        Real.sqrt v * heatFlow ((n : ℝ)+1) (L (r n) ω) z
    let S (n : ℕ) (z : Plane) :=
      ∫ q in Ioo (r n) t, HeatDuhamel.source l (t-q) (V q ω) (V q ω) z
    have hT (z : Plane) : Tendsto (fun n => T n z) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using
        (hVω z).sub (tendsto_const_nhds.mul (hLω z) (f := fun _ => Real.sqrt v))
    have hS (z : Plane) (hz : IntegrableOn (fun q =>
        HeatDuhamel.source l (t-q) (V q ω) (V q ω) z) (Iio t)) :
        Tendsto (fun n => S n z) atTop (𝓝 (∫ q in Iio t,
          HeatDuhamel.source l (t-q) (V q ω) (V q ω) z)) :=
      past_drift_tendsto hz
    have hlim := ((hT x).sub (hT 0)).add (((hS x hIx).sub (hS 0 hI₀)).div_const 2)
    have hEq (n : ℕ) : t - r n = (n : ℝ)+1 := by dsimp only [r]; ring
    let a := V t ω x - Real.sqrt v * L t ω x - (V t ω 0 - Real.sqrt v * L t ω 0)
    have he (n : ℕ) : a = T n x - T n 0 + (S n x - S n 0) / 2 := by
      have h := hh n
      rw [hEq] at h
      exact h
    have hconst : Tendsto (fun n => T n x - T n 0 + (S n x - S n 0) / 2)
        atTop (𝓝 a) := tendsto_const_nhds.congr he
    have ha := tendsto_nhds_unique hconst hlim
    dsimp only [Q, centeredHeatDuhamel, HeatDuhamel.source]
    dsimp only [a, HeatDuhamel.source] at ha
    linarith only [ha]
  let e := TopologicalSpace.denseSeq Plane
  filter_upwards [ae_all_iff.2 (fun n => heach (e n)), hVreg t, (hLreg t).1, hQ] with
    ω hω hVp hLp hQω
  let f : Height := ⟨fun x => V t ω x - Real.sqrt v * L t ω x,
    (V t ω).continuous.sub (continuous_const.mul (L t ω).continuous)⟩
  let g : Height := ⟨Q ω, hQω.1.continuous⟩
  have hDiff : ∀ x, f x - f 0 = g x - g 0 :=
    congrFun ((TopologicalSpace.denseRange_denseSeq Plane).equalizer
      (f.continuous.sub continuous_const) (g.continuous.sub continuous_const) (funext hω))
  have hg : cellMean l g = 0 := hQω.2.2
  have hf : cellMean l f = 0 := by
    let k : Height := ⟨fun x => Real.sqrt v * L t ω x, continuous_const.mul (L t ω).continuous⟩
    change cellMean l (V t ω - k) = 0
    rw [Pullback.mean_sub (zero_lt_one.trans_le hl) hlt, hVp.2.1]
    have hk : cellMean l k = Real.sqrt v * cellMean l (L t ω) := by
      unfold cellMean
      change _ * (∫ x in cell l, Real.sqrt v * L t ω x) = _
      rw [integral_const_mul]
      ring
    rw [hk, hLp.2.1, mul_zero, sub_zero]
  exact fun x => congrArg (fun F : Height => F x) (eq_of_differences
    (zero_lt_one.trans_le hl) hlt hf hg hDiff)

end KPZ.LinearExpansion
