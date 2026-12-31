module

public import KPZ.Proofs.Sec05.Value.Stationary
import KPZ.Proofs.Sec05.Value.Heat
import KPZ.Proofs.Sec05.Value.Spatial
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Foundations.Flow.Existence.Data
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Common.Laplacian

/-!
# Removing the heat smoothing time

The short-time drift in the proof of Corollary 5.3 is read from the heat expansion.
Stationary derivative moments dominate the difference quotients at zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Laplacian

namespace KPZ.ValueProof

open Foundations FlowExistence

private noncomputable def jets (h : Height) (i : ℕ) := (jetSup i h).toReal

private noncomputable def jetBound (h : Height) : ℝ := max (jets h 1) (max (jets h 2) (jets h 3))

private theorem measurable_jetBound : Measurable jetBound :=
  (measurable_jetSup 1).ennreal_toReal.max
    ((measurable_jetSup 2).ennreal_toReal.max (measurable_jetSup 3).ennreal_toReal)

private theorem jetBound_nonneg (h : Height) : 0 ≤ jetBound h :=
  ENNReal.toReal_nonneg.trans (le_max_left _ _)

private theorem jetBound_data (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) :
    Integrable (fun h => (1 + jetBound h) ^ 6) μ ∧
    ∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ jetBound h := by
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨C, hC⟩ := hM η d l hd hdl hlt 3 6 v (by norm_num)
  obtain ⟨hs, hm⟩ := hC v hv le_rfl μ hμ
  have hJ (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : (∫⁻ h : Height, jetSup i h ^ (6 : ℕ) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono_ae ?_).trans hm)
    filter_upwards [hs] with h hh
    have hu : jetSup i h ≤ ⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ := by
      unfold jetSup
      apply iSup_le
      intro k
      rw [spatialJet_apply i hh]
      exact le_iSup (fun x => ‖iteratedFDeriv ℝ i h x‖ₑ) (denseSeq Plane k)
    rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_rpow hu (by norm_num)).trans
      ((Finset.single_le_sum (f := fun j => (⨆ x, ‖iteratedFDeriv ℝ j h x‖ₑ) ^ (6 : ℝ))
        (fun _ _ => bot_le) (Finset.mem_Icc.mpr ⟨hi,hi'⟩)).trans
          (le_add_of_nonneg_left bot_le))
  have hjet (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : Integrable (fun h => jets h i ^ 6) μ := by
    have he := integrable_toReal_of_lintegral_ne_top
      (((measurable_jetSup i).pow_const (6 : ℕ)).aemeasurable (μ := μ)) (hJ i hi hi')
    simpa only [ENNReal.toReal_pow, jets] using he
  have hb (h : Height) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : jets h i ≤ jetBound h := by
    interval_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have he : ∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ jetBound h := by
    have hn (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : ∀ᵐ h ∂μ, jetSup i h ≠ ⊤ := by
      filter_upwards [ae_lt_top ((measurable_jetSup i).pow_const (6 : ℕ)) (hJ i hi hi')] with h hh
      intro he
      simp only [he, ENNReal.top_pow (by decide : (6 : ℕ) ≠ 0), lt_self_iff_false] at hh
    filter_upwards [hs, hn 1 (by decide) (by decide), hn 2 (by decide) (by decide), hn 3 (by decide) (by decide)]
      with h hs h1 h2 h3
    refine ⟨hs, fun i hi hi' x => ?_⟩
    have hfin : jetSup i h ≠ ⊤ := by interval_cases i <;> assumption
    have hj := enorm_spatialJet_le i h x
    rw [spatialJet_apply i hs] at hj
    exact (by simpa only [jets, enorm, ENNReal.coe_toReal, coe_nnnorm] using
      ENNReal.toReal_mono hfin hj : ‖iteratedFDeriv ℝ i h x‖ ≤ jets h i).trans (hb h i hi hi')
  refine ⟨?_,he⟩
  let J (h : Height) := jets h 1 ^ 6 + jets h 2 ^ 6 + jets h 3 ^ 6
  have hJint : Integrable J μ := ((hjet 1 (by decide) (by decide)).add (hjet 2 (by decide) (by decide))).add
    (hjet 3 (by decide) (by decide))
  refine (((integrable_const (1 : ℝ)).add hJint).const_mul 64).mono'
    ((measurable_jetBound.const_add 1).pow_const 6).aestronglyMeasurable (Eventually.of_forall fun h => ?_)
  have hBJ : jetBound h ^ 6 ≤ J h := by
    unfold jetBound
    rcases max_cases (jets h 1) (max (jets h 2) (jets h 3)) with ⟨he,_⟩ | ⟨he,_⟩
    · rw [he]
      dsimp only [J]
      linarith only [show 0 ≤ jets h 2 ^ 6 by positivity, show 0 ≤ jets h 3 ^ 6 by positivity]
    · rw [he]
      rcases max_cases (jets h 2) (jets h 3) with ⟨he',_⟩ | ⟨he',_⟩
      all_goals rw [he']; dsimp only [J]
      · linarith only [show 0 ≤ jets h 1 ^ 6 by positivity, show 0 ≤ jets h 3 ^ 6 by positivity]
      · linarith only [show 0 ≤ jets h 1 ^ 6 by positivity, show 0 ≤ jets h 2 ^ 6 by positivity]
  have hb' : (1 + jetBound h) ^ 6 ≤ 64 * (1 + jetBound h ^ 6) := by
    have hB := jetBound_nonneg h
    rcases le_total (jetBound h) 1 with hp | hp
    · have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + jetBound h by positivity)
        (show 1 + jetBound h ≤ 2 by linarith only [hp]) 6
      linarith only [hpow, show 0 ≤ jetBound h ^ 6 by positivity]
    · have h := pow_le_pow_left₀ (show 0 ≤ 1 + jetBound h by positivity)
        (show 1 + jetBound h ≤ 2 * jetBound h by linarith only [hp]) 6
      rw [mul_pow] at h
      linarith only [h]
  rw [Real.norm_of_nonneg (by positivity)]
  change (1 + jetBound h) ^ 6 ≤ 64 * (1 + J h)
  exact hb'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hBJ) (by norm_num))

private theorem initial_bounds {μ : Measure Height}
    (hs : ∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ jetBound h) :
    let M (h : Height) := (1 + jetBound h) ^ 6
    (∀ᵐ h ∂μ, ∀ x, ‖gradientSq (h,x)‖ ≤ M h) ∧
    (∀ᵐ h ∂μ, ∀ x, ‖heightLaplacian (h,x)‖ ≤ 2 * M h) := by
  intro M
  have hpow (h : Height) (i : ℕ) (hi : i ≤ 6) : jetBound h ^ i ≤ M h :=
    (pow_le_pow_left₀ (jetBound_nonneg h) (le_add_of_nonneg_left zero_le_one) i).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (jetBound_nonneg h)) hi)
  constructor
  · filter_upwards [hs] with h hh x
    simp only [gradientSq, Real.norm_of_nonneg (sq_nonneg _), ← norm_iteratedFDeriv_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hh.2 1 (by decide) (by decide) x) 2).trans (hpow h 2 (by decide))
  · filter_upwards [hs] with h hh x
    rw [heightLaplacian_eq hh.1]
    apply KPZ.norm_laplacian_le
    exact (hh.2 2 (by decide) (by decide) x).trans (by simpa only [pow_one] using hpow h 1 (by decide))

/-- The expected heat slope at zero is half the mean gradient energy of the initial height. -/
public theorem initial_heat_slope (hI : StationaryInvariance.Stmt) (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) :
    let a (h : Height) := cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2)
    Integrable a μ ∧ Tendsto
      (fun s => (expectedHeight μ s - ∫ h : Height, h 0 ∂μ) / s) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ h, a h ∂μ) / 2)) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  intro a
  obtain ⟨hj, hs⟩ := jetBound_data hM hd hv hdl hlt hμ
  obtain ⟨hg, hL⟩ := initial_bounds (μ := μ) hs
  have hlaw := translateHeight_law hI hd hv hdl hlt hμ
  obtain ⟨hGi, hai, hA⟩ := expected_cell hl hlt measurable_gradientSq hj hg hlaw
    (fun x => Eventually.of_forall fun h => gradientSq_translate h x)
  obtain ⟨hLi, hLzero⟩ := expected_laplacian_zero hl hlt measurable_id
    ((hs.and hμ.2.1).mono fun _ hh => ⟨hh.1.1, hh.2.1⟩)
    (hj.const_mul 2) hL hlaw (fun _ => Eventually.of_forall fun _ => rfl)
  let F (s : ℝ) (h : Height) := (smoothedHeight s h 0 - h 0) / s
  let D (h : Height) := (heightLaplacian (h,0) + gradientSq (h,0)) / 2
  obtain ⟨C, hC, hEst⟩ := smoothed_at_zero_estimate
  let M (h : Height) := C * (Real.exp (4 * osc h) + (1 + jetBound h) ^ 6)
  have hMi : Integrable M μ :=
    ((integrable_exp_osc hM hd hv hdl hlt hμ (by norm_num : (1 : ℝ) ≤ 4)).add hj).const_mul C
  have hF (s : ℝ) : Measurable (F s) := by
    have hm : Measurable (fun h : Height => smoothedHeight s h 0) := by
      change Measurable ((fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∘
        fun h => ((s,h),0))
      exact maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    exact (hm.sub (ContinuousMap.measurable_eval 0)).div_const s
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  have hlim : Tendsto (fun s => ∫ h, F s h ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ h, D h ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hMi ?_
    · exact Eventually.of_forall fun t => (hF t).aestronglyMeasurable
    · filter_upwards [htpos, ht₁] with t ht ht'
      filter_upwards [hμ.2.1, hs] with h hh hhs
      have hb := (hEst hl hlt hh.1 (hhs.1.of_le (by simp)) hhs.2 ht ht' 0).2
      have hsquare : Real.exp (2 * osc h) * (1 + jetBound h) ^ 3 ≤
          Real.exp (4 * osc h) + (1 + jetBound h) ^ 6 := by
        have he : Real.exp (2 * osc h) ^ 2 = Real.exp (4 * osc h) := by
          rw [← Real.exp_nat_mul]
          norm_num
          ring_nf
        have hh := sq_nonneg (Real.exp (2 * osc h) - (1 + jetBound h) ^ 3)
        rw [← he]
        nlinarith only [hh, sq_nonneg (Real.exp (2 * osc h)), sq_nonneg ((1 + jetBound h) ^ 3)]
      exact (by simpa only [Real.norm_eq_abs, F] using hb : ‖F t h‖ ≤ _).trans
        (by simpa only [← mul_assoc, M] using mul_le_mul_of_nonneg_left hsquare hC)
    · filter_upwards [hμ.2.1, hs] with h hh hhs
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero_norm' (a := fun t => C * Real.exp (3 * osc h) * (1 + jetBound h) ^ 6 * Real.sqrt t) ?_ ?_
      · filter_upwards [htpos, ht₁] with t ht ht'
        have hb := (hEst hl hlt hh.1 (hhs.1.of_le (by simp)) hhs.2 ht ht' 0).1
        simpa only [D, F, heightLaplacian_eq hhs.1, gradientSq, Real.norm_eq_abs, abs_abs] using hb
      · simpa only [Real.sqrt_zero, mul_zero] using
          ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul
            (C * Real.exp (3 * osc h) * (1 + jetBound h) ^ 6)
  have hD : (∫ h, D h ∂μ) = (∫ h, a h ∂μ) / 2 := by
    simp only [D, integral_div]
    simp only [id_eq] at hLi hLzero
    rw [integral_add hLi hGi, hLzero, zero_add, ← hA]
    rfl
  refine ⟨hai, ?_⟩
  rw [hD] at hlim
  have ho := integrable_osc hM hd hv hdl hlt hμ
  have hh0 : Integrable (fun h : Height => h 0) μ := by
    refine ho.mono (ContinuousMap.measurable_eval (0 : Plane)).aestronglyMeasurable ?_
    filter_upwards [hμ.2.1] with h hh
    rw [Real.norm_eq_abs]
    have hb : |h 0| ≤ osc h := by
      simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 (0 : Plane)
    exact hb.trans (le_abs_self _)
  apply hlim.congr'
  filter_upwards [htpos] with t ht
  simp only [F, integral_div]
  rw [integral_sub (integrable_smoothed hl hlt hμ.2.1 ho ht) hh0]
  rfl

end KPZ.ValueProof
