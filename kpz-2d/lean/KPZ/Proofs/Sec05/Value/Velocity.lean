module

public import KPZ.Statements.Sec05.Value
public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Sec05.Value.Stationary
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Sec05.Value.Initial
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean velocity

Corollary 5.3. The time increment is independent
of the smoothing time. Its common rate can therefore be read at zero smoothing time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.ValueProof

open Foundations

private theorem fixed_increment_rate
    (F Γ A : ℝ → ℝ) (F₀ γ : ℝ)
    (hF : ∀ s > 0, HasDerivAt F (A s) s)
    (hΓ : ∀ s > 0, ∀ T ≥ 0, Γ T = F (s + T) - F s)
    (h₀ : Tendsto (fun t => (F t - F₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 γ)) :
    (∀ s > 0, A s = γ) ∧ ∀ T ≥ 0, Γ T = γ * T := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h₂ : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, htpos.mono fun t ht => mul_pos (by norm_num) ht⟩
    simpa only [mul_zero, id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul 2
  have hγ : Tendsto (fun t => Γ t / t) (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
    have hh := ((h₀.comp h₂).const_mul 2).sub h₀
    rw [show 2 * γ - γ = γ by ring] at hh
    apply hh.congr'
    filter_upwards [htpos] with t ht
    dsimp only [Function.comp_apply]
    rw [hΓ t ht t ht.le, show t + t = 2 * t by ring]
    field_simp [ht.ne']
    ring
  have hA (s : ℝ) (hs : 0 < s) : A s = γ := by
    apply tendsto_nhds_unique _ hγ
    apply (hF s hs).tendsto_slope_zero_right.congr'
    filter_upwards [htpos] with t ht
    rw [hΓ s hs t ht.le, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨hA, fun T hT => ?_⟩
  rw [hΓ 1 (by norm_num) T hT]
  have hi : IntervalIntegrable (fun _ : ℝ => γ) volume 1 (1 + T) := intervalIntegrable_const
  have hDiff (x : ℝ) (hx : x ∈ uIcc 1 (1+T)) : HasDerivAt F γ x := by
    rw [uIcc_of_le (by linarith only [hT] : (1 : ℝ) ≤ 1 + T)] at hx
    have hx' : 0 < x := zero_lt_one.trans_le hx.1
    rw [← hA x hx']
    exact hF x hx'
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff hi, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, smul_eq_mul, mul_comm]

private theorem mean_velocity_calculation (hV : ValueDriftCentres.Stmt) (hK : StationaryKernel.Stmt)
    (hI : StationaryInvariance.Stmt) (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) :
    let a (h : Height) := cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2)
    let w := pairPotential η d v 0
    let A₀ := ∫ h, a h ∂μ
    Integrable a μ ∧ A₀ - w ≤ 0 ∧
    (∀ s > 0, Integrable (fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) μ ∧
      (∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ) -
        expectedEnergy η d v l μ s = A₀ - w) ∧
    ∀ T ≥ 0, let Δ (p : Height × Ω) :=
        cellMean l (flow η d v ξ 0 T p.1 p.2) - cellMean l p.1
      Integrable Δ (μ.prod P) ∧ (∫ p, Δ p ∂μ.prod P) = T / 2 * (A₀ - w) := by
  intro a w A₀
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let φ := expectedHeight μ
  let φ₀ := ∫ h : Height, h 0 ∂μ
  let A (s : ℝ) := ∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ
  let e (s : ℝ) := closedEnergy η d v l μ (max 0 s)
  let J (s : ℝ) := ∫ t in (0 : ℝ)..s, e t
  let F (s : ℝ) := φ s - J s / 2
  let Δ (T : ℝ) (p : Height × Ω) := cellMean l (flow η d v ξ 0 T p.1 p.2) - cellMean l p.1
  let Γ (T : ℝ) := ∫ p, Δ T p ∂μ.prod P
  let γ := (A₀ - w) / 2
  have hec : Continuous e :=
    (closedEnergy_continuousOn hd hv hdl hlt hμ).comp_continuous
      (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  have he₀ : e 0 = w := by simp only [e, max_self, closedEnergy, lt_irrefl, ite_false, w]
  have he (s : ℝ) (hs : 0 < s) : e s = expectedEnergy η d v l μ s := by
    simp only [e, max_eq_right hs.le, closedEnergy, ite_eq_left hs]
  have hJ (s : ℝ) : HasDerivAt J (e s) s :=
    intervalIntegral.integral_hasDerivAt_right (hec.intervalIntegrable _ _)
      hec.aestronglyMeasurable.stronglyMeasurableAtFilter hec.continuousAt
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F ((A s - e s) / 2) s := by
    have hf := (expectedHeight_derivative hI hM hd hv hdl hlt hμ hs).2
    exact (hf.sub ((hJ s).div_const 2)).congr_deriv (by ring)
  obtain ⟨ha, hφ₀⟩ := initial_heat_slope hI hM hd hv hdl hlt hμ
  have hF₀ : Tendsto (fun t => (F t - φ₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
    have hJ₀ : Tendsto (fun t => J t / t) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa only [zero_add, J, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
        div_eq_inv_mul, he₀] using (hJ 0).tendsto_slope_zero_right
    have hh := hφ₀.sub (hJ₀.div_const 2)
    rw [show (∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) / 2 - w / 2 =
        γ by change A₀ / 2 - w / 2 = (A₀ - w) / 2; ring] at hh
    apply hh.congr
    intro t
    change (φ t - φ₀) / t - J t / t / 2 = (F t - φ₀) / t
    unfold F
    ring
  have hΓ (s : ℝ) (hs : 0 < s) (T : ℝ) (hT : 0 ≤ T) : Γ T = F (s + T) - F s := by
    have hf := (stationary_mean_increment hV hK hM hd hv hdl hlt hμ hξ hT
      (show T < s + T by linarith only [hs])).2
    change Γ T = _ at hf
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, sub_zero] at hf
    have hI : (∫ t in s..s+T, expectedEnergy η d v l μ t) = J (s+T) - J s := by
      have hh : (∫ t in s..s+T, expectedEnergy η d v l μ t) = ∫ t in s..s+T, e t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_add_of_nonneg_right hT)] at ht
        exact (he t (hs.trans_le ht.1)).symm
      rw [hh]
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hec.intervalIntegrable (μ := volume) 0 s)
        (hec.intervalIntegrable s (s+T))
      change J s + (∫ t in s..s+T, e t) = J (s+T) at hsum
      linarith only [hsum]
    rw [hI] at hf
    dsimp only [F, φ]
    linarith only [hf]
  obtain ⟨hRate, hΓrate⟩ := fixed_increment_rate F Γ (fun s => (A s - e s) / 2) φ₀ γ hF hΓ hF₀
  have hsign : A₀ - w ≤ 0 := by
    have ho := integrable_osc hM hd hv hdl hlt hμ
    let M := ∫ h : Height, |osc h| ∂μ
    have hM₀ : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
    have hb (s : ℝ) (hs : 0 < s) : |φ s| ≤ M := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ho.abs ?_
      filter_upwards [hμ.2.1] with h hh
      rw [Real.norm_eq_abs]
      exact (smoothed_abs_le hs (fun x => by
        simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 x) 0).trans (le_abs_self _)
    by_contra! hpos
    have hγp : 0 < γ := by dsimp only [γ]; positivity
    let T := (2 * M + 1) / γ
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hi : 0 ≤ J (1 + T) - J 1 := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hec.intervalIntegrable (μ := volume) 0 1)
        (hec.intervalIntegrable 1 (1 + T))
      change J 1 + _ = J (1+T) at h
      rw [← h, add_sub_cancel_left]
      exact intervalIntegral.integral_nonneg (by linarith only [hT])
        (fun s _ => closedEnergy_nonneg hd hv hdl hlt hμ (max 0 s))
    have hg := (hΓrate T hT).symm.trans (hΓ 1 (by norm_num) T hT)
    have hγT : γ * T = 2 * M + 1 := by dsimp only [T]; field_simp
    rw [hγT] at hg
    dsimp only [F] at hg
    linarith only [hg, hi, (abs_le.mp (hb 1 (by norm_num))).1,
      (abs_le.mp (hb (1+T) (by linarith only [hT]))).2]
  refine ⟨ha, hsign, ?_, ?_⟩
  · intro s hs
    refine ⟨(expectedHeight_derivative hI hM hd hv hdl hlt hμ hs).1, ?_⟩
    have h := hRate s hs
    rw [he s hs] at h
    change A s - expectedEnergy η d v l μ s = A₀ - w
    dsimp only [γ] at h
    linarith only [h]
  · intro T hT
    refine ⟨(stationary_mean_increment hV hK hM hd hv hdl hlt hμ hξ hT
      (show T < 1 + T by linarith)).1, ?_⟩
    change Γ T = _
    rw [hΓrate T hT]
    dsimp only [γ]
    ring

end KPZ.ValueProof

namespace KPZ

open Foundations ValueProof

/-- Corollary 5.3, the velocity identity and sign. -/
public theorem meanVelocity_partIdentity_of (h2 : ValueDriftCentres.Stmt)
    (h3 : StationaryKernel.Stmt) (h4 : StationaryInvariance.Stmt) (h5 : StationaryMoments.Stmt) :
    MeanVelocity.partIdentity.Stmt := by
  intro η d v l hd hv hdl hlt μ hμ s hs
  obtain ⟨Ω, _, P, ξ, hP, hξ⟩ := whiteNoiseExists l ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨ξ', hξ', _⟩ := regularVersion l Ω P ξ hξ
  obtain ⟨ha, hsign, hr, _⟩ := mean_velocity_calculation h2 h3 h4 h5 hd hv hdl hlt hμ hξ'
  exact ⟨(hr s hs).1, integrable_energy hd hv hdl hlt hμ hs, ha, (hr s hs).2, hsign⟩

/-- Corollary 5.3, the mean change of the spatial average. -/
public theorem meanVelocity_partDrift_of (h2 : ValueDriftCentres.Stmt)
    (h3 : StationaryKernel.Stmt) (h4 : StationaryInvariance.Stmt) (h5 : StationaryMoments.Stmt) :
    MeanVelocity.partDrift.Stmt := by
  intro η d v l hd hv hdl hlt μ hμ Ω _ P _ ξ hξ T hT
  exact (mean_velocity_calculation h2 h3 h4 h5 hd hv hdl hlt hμ hξ).2.2.2 T hT

end KPZ
