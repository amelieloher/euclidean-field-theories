module

public import KPZ.Defs.Flow
import KPZ.Proofs.Foundations.Flow.Weak.WeightedNoise
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.Analysis.Calculus.Deriv.Prod
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Flow.Basic.Cell

/-!
# Noise tested against a time-dependent spatial function

Time integration by parts on the deterministic profiles of the constant paths
identifies the white-noise test with the mollification of the space-time test
in Section 2 and Section 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

/-- Time derivative of a test function on time-space. -/
@[expose] public noncomputable def flowWeakTimeDeriv (φ : ℝ × Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  fderiv ℝ φ p (1, 0)

public theorem flowWeak_timeDeriv_continuous {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ) :
    Continuous (flowWeakTimeDeriv φ) :=
  (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hφ.continuous_fderiv (by norm_num))

public theorem flowWeak_timeDeriv_spec {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ)
    (q : ℝ) (x : Plane) :
    HasDerivAt (fun q' => φ (q', x)) (flowWeakTimeDeriv φ (q, x)) q := by
  have hline : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Plane)) q := by
    simpa only [id_eq] using (hasDerivAt_id q).prodMk (hasDerivAt_const q x)
  exact (hφ.differentiable (by norm_num) (q, x)).hasFDerivAt.comp_hasDerivAt q hline

private theorem indicator_time_integral {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ)
    {r t : ℝ} (_hrt : r ≤ t) (u : ℝ) (x : Plane) :
    ∫ q in Icc r t, ((Icc r q).indicator (1 : ℝ → ℝ) u) * flowWeakTimeDeriv φ (q, x) =
      (Icc r t).indicator (fun u => φ (t, x) - φ (u, x)) u := by
  by_cases hu : u ∈ Icc r t
  · have he (q : ℝ) : ((Icc r q).indicator (1 : ℝ → ℝ) u) * flowWeakTimeDeriv φ (q, x) =
        (Ici u).indicator (fun q => flowWeakTimeDeriv φ (q, x)) q := by
      by_cases hq : u ≤ q
      · simp only [indicator_of_mem (show u ∈ Icc r q from ⟨hu.1, hq⟩), indicator_of_mem (show q ∈ Ici u from hq),
          Pi.one_apply, one_mul]
      · simp only [indicator_of_notMem (fun hu' : u ∈ Icc r q => hq hu'.2),
          indicator_of_notMem (show q ∉ Ici u from hq), zero_mul]
    have hI : Ici u ∩ Icc r t = Icc u t := by
      ext q
      exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1, ⟨hu.1.trans hq.1, hq.2⟩⟩⟩
    simp_rw [he]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hI,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2, indicator_of_mem hu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => flowWeak_timeDeriv_spec hφ q x)
      (((flowWeak_timeDeriv_continuous hφ).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  · rw [indicator_of_notMem hu]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with q hq
    have hu' : u ∉ Icc r q := fun hu' => hu ⟨hu'.1, hu'.2.trans hq.2⟩
    rw [indicator_of_notMem hu', zero_mul]
    rfl

private theorem flat_noise_identity (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ)
    {r t : ℝ} (hrt : r ≤ t) (p : ℝ × Plane)
    (hi : Integrable (fun a : ℝ × Plane => flowWeakTimeDeriv φ a * pathProfileFun η d v l
      (Icc r a.1) (ContinuousMap.const ℝ a.2) p)
      ((volume.restrict (Icc r t)).prod (volume.restrict (cell l)))) :
    (∫ x in cell l, φ (t, x) * pathProfileFun η d v l (Icc r t) (ContinuousMap.const ℝ x) p) -
      (∫ a : ℝ × Plane, flowWeakTimeDeriv φ a * pathProfileFun η d v l
        (Icc r a.1) (ContinuousMap.const ℝ a.2) p
        ∂(volume.restrict (Icc r t)).prod (volume.restrict (cell l))) =
      (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ x in cell l, φ (p.1, x) * periodize l (rescale d η) (x - p.2) := by
  let R (x : Plane) := Real.sqrt v * periodize l (rescale d η) (x - p.2)
  have he (x : Plane) : (∫ q in Icc r t, flowWeakTimeDeriv φ (q, x) * pathProfileFun η d v l
      (Icc r q) (ContinuousMap.const ℝ x) p) =
      (Icc r t).indicator (fun u => φ (t, x) - φ (u, x)) p.1 * R x := by
    have hI (q : ℝ) : flowWeakTimeDeriv φ (q, x) * pathProfileFun η d v l
        (Icc r q) (ContinuousMap.const ℝ x) p =
        ((Icc r q).indicator (1 : ℝ → ℝ) p.1 * flowWeakTimeDeriv φ (q, x)) * R x := by
      dsimp only [pathProfileFun, ContinuousMap.const_apply, R]
      ring
    simp_rw [hI]
    rw [integral_mul_const, indicator_time_integral hφ hrt p.1 x]
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  by_cases hpr : p.1 ∈ Icc r t
  · simp only [indicator_of_mem hpr, Pi.one_apply, one_mul, pathProfileFun, ContinuousMap.const_apply, mul_one]
    have hR : Continuous R :=
      continuous_const.mul ((Profile.continuous_periodized_rescale η hl hd).comp
        (continuous_id.sub continuous_const))
    have ht : IntegrableOn (fun x => φ (t, x) * R x) (cell l) :=
      KPZ.Foundations.FlowProof.integrable_cell hl hlt ((hφ.continuous.comp
        (continuous_const.prodMk continuous_id)).mul hR)
    have hu : IntegrableOn (fun x => (φ (t, x) - φ (p.1, x)) * R x) (cell l) :=
      KPZ.Foundations.FlowProof.integrable_cell hl hlt
        (((hφ.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (hφ.continuous.comp (continuous_const.prodMk continuous_id))).mul hR)
    change (∫ x in cell l, φ (t, x) * R x) - (∫ x in cell l, (φ (t, x) - φ (p.1, x)) * R x) = _
    rw [← integral_sub ht hu, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only [R]; ring
  · simp only [indicator_of_notMem hpr, pathProfileFun, mul_zero, zero_mul, integral_zero, sub_zero]

/-- The white-noise term in the weak identity, with the corresponding deterministic test. -/
public theorem flowWeak_test_noise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hrt : r ≤ t) {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ) :
    ∃ g : NoiseSpace l,
      g =ᵐ[spaceTimeMeasure l] (fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ x in cell l, φ (p.1, x) * periodize l (rescale d η) (x - p.2)) ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun x => φ (t, x) * noiseField η d v ξ r t x ω) (cell l) ∧
        Integrable (fun p : ℝ × Plane => flowWeakTimeDeriv φ p * noiseField η d v ξ r p.1 p.2 ω)
          ((volume.restrict (Icc r t)).prod (volume.restrict (cell l))) ∧
        ξ g ω = (∫ x in cell l, φ (t, x) * noiseField η d v ξ r t x ω) -
          ∫ q in r..t, ∫ x in cell l, flowWeakTimeDeriv φ (q, x) * noiseField η d v ξ r q x ω := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Q : Measure Plane := volume.restrict (cell l)
  let T : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure Q := ⟨by
    simp only [Q, Measure.restrict_apply_univ]
    exact (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt measure_closedBall_lt_top⟩
  let : IsFiniteMeasure T := ⟨by
    simp only [T, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have htφ : Continuous (fun x => φ (t, x)) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    htφ.continuousOn
  have hK := (isCompact_Icc (a := r) (b := t)).prod (isCompact_closedBall (0 : Plane) l.toReal)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (flowWeak_timeDeriv_continuous hφ).continuousOn
  have hcell := ae_restrict_mem (μ := (volume : Measure Plane))
    (KPZ.Maps.measurableSet_cell l)
  have htime := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc r t) measurableSet_Icc
  have hCb₀ : ∀ᵐ x ∂Q, |φ (t, x)| ≤ max C₀ 0 := by
    filter_upwards [hcell] with x hx
    exact (hC₀ x (KPZ.cell_subset_ball hl hlt hx)).trans (le_max_left _ _)
  have hCb₁ : ∀ᵐ p ∂T.prod Q, |flowWeakTimeDeriv φ p| ≤ max C₁ 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime,
      Measure.quasiMeasurePreserving_snd.ae hcell] with p hp₁ hp₂
    exact (hC₁ p ⟨hp₁, KPZ.cell_subset_ball hl hlt hp₂⟩).trans (le_max_left _ _)
  obtain ⟨g₀, hg₀, hξ₀, _, hi₀⟩ := flowWeak_weighted_noise (Q := Q) hξ η hd hv hdl hlt hrt
    (q := fun _ => t) measurable_const (Eventually.of_forall fun _ => ⟨hrt, le_rfl⟩)
    (x := id) measurable_id htφ.measurable (le_max_right _ _) hCb₀
  obtain ⟨g₁, hg₁, hξ₁, hg₁i, hi₁⟩ := flowWeak_weighted_noise (Q := T.prod Q) hξ η hd hv hdl hlt hrt
    measurable_fst (Measure.quasiMeasurePreserving_fst.ae htime) measurable_snd
    (flowWeak_timeDeriv_continuous hφ).measurable (le_max_right _ _) hCb₁
  refine ⟨g₀ - g₁, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub g₀ g₁, hg₀, hg₁, hg₁i] with p hg h0 h1 hi
    rw [hg, Pi.sub_apply, h0, h1]
    exact flat_noise_identity η hd hl hlt hφ hrt p hi
  · filter_upwards [hξ.ae_eval_smul_add (-1) g₁ g₀, hξ₀, hξ₁, hi₀, hi₁] with ω hlin h0 h1 h0i h1i
    refine ⟨h0i, h1i, ?_⟩
    rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc, ← integral_prod _ h1i]
    have hξeq : ξ (g₀ - g₁) ω = ξ g₀ ω - ξ g₁ ω := by
      have he : (-1 : ℝ) • g₁ + g₀ = g₀ - g₁ := by rw [neg_smul, one_smul, sub_eq_add_neg, add_comm]
      rw [he, neg_mul, one_mul] at hlin
      linarith only [hlin]
    rw [hξeq, h0, h1]
    rfl

end KPZ.Foundations
