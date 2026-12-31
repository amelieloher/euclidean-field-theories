module

public import KPZ.Proofs.Foundations.LinearField.HeatSeries
public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Common.Noise

/-! Square-integrable mode tests for the stationary heat convolution. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

/-- Damping on the past of the observation time. -/
@[expose] public noncomputable def pastExp (a t : ℝ) (s : ℝ) : ℝ :=
  if s < t then Real.exp (-a * (t - s)) else 0

public theorem measurable_pastExp (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => pastExp a p.1 p.2) := by
  unfold pastExp
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
    measurable_const

public theorem pastExp_nonneg (a t s : ℝ) : 0 ≤ pastExp a t s := by
  unfold pastExp
  split <;> positivity

private theorem pastExp_indicator (a t : ℝ) :
    pastExp a t = (Iio t).indicator (fun s => Real.exp (-a * t) * Real.exp (a * s)) := by
  funext s
  by_cases h : s < t
  · simp only [pastExp, h, ↓reduceIte, indicator_of_mem (mem_Iio.mpr h), ← Real.exp_add]
    congr 1
    ring
  · simp [pastExp, h]

private theorem pastExp_integrable {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (pastExp a t) := by
  rw [pastExp_indicator, integrable_indicator_iff measurableSet_Iio]
  exact ((integrableOn_exp_mul_Iic ha t).mono_set Iio_subset_Iic_self).const_mul _

private theorem pastExp_sq (a t s : ℝ) : pastExp a t s ^ 2 = pastExp (2 * a) t s := by
  by_cases h : s < t
  · simp only [pastExp, h, ↓reduceIte, pow_two, ← Real.exp_add]
    congr 1
    ring
  · simp [pastExp, h]

private theorem integral_pastExp {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ s, pastExp a t s) = a⁻¹ := by
  rw [pastExp_indicator, integral_indicator measurableSet_Iio, integral_const_mul,
    setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_Iic ha]
  rw [div_eq_mul_inv, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- A common (L^2) envelope for the modes, with a bound independent of time. -/
public theorem pastExp_memLp {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∃ h : MemLp (fun p : ℝ × Plane => pastExp a t p.1) 2 (spaceTimeMeasure l),
      ‖h.toLp _‖ ^ 2 = l.toReal ^ 2 * (2 * a)⁻¹ := by
  have hv := KPZ.Foundations.Tools.volume_cell_eq hl hlt
  have hfin : IsFiniteMeasure (volume.restrict (cell l)) :=
    ⟨by rw [Measure.restrict_apply_univ, hv]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable (fun p : ℝ × Plane => pastExp a t p.1) :=
    (measurable_pastExp a).comp (measurable_const.prodMk measurable_fst)
  have hi : Integrable (fun p : ℝ × Plane => pastExp (2 * a) t p.1) (spaceTimeMeasure l) := by
    rw [KPZ.spaceTimeMeasure_eq]
    exact (pastExp_integrable (by positivity : 0 < 2 * a) t).comp_fst (ν := volume.restrict (cell l))
  have hs : MemLp (fun p : ℝ × Plane => pastExp a t p.1) 2 (spaceTimeMeasure l) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simpa only [Real.norm_of_nonneg (pastExp_nonneg a t _), pastExp_sq] using hi
  refine ⟨hs, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ p : ℝ × Plane, pastExp (2 * a) t p.1 ∂spaceTimeMeasure l := by
      apply integral_congr_ae
      filter_upwards [hs.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, RCLike.conj_to_real]
      rw [show hs.toLp _ p = pastExp a t p.1 from hp, ← pow_two, pastExp_sq]
    _ = _ := by
      rw [KPZ.spaceTimeMeasure_eq, integral_fun_fst, integral_pastExp (by positivity : 0 < 2 * a),
        Measure.real, Measure.restrict_apply_univ, hv, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- The complex noise test, with the negative sign in the Fourier character. -/
@[expose] public noncomputable def modeProfile (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (N : ℝ) (m : Fin 2 → ℤ) (t : ℝ) (p : ℝ × Plane) : ℂ :=
  if m = 0 then 0 else
    (pastExp (N * ‖angularFrequency l m‖ ^ 2 / 2) t p.1 : ℂ) *
      (cutoffCoefficient η d l m : ℂ) * character (-angularFrequency l m) p.2

public theorem measurable_modeProfile (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (N : ℝ) (m : Fin 2 → ℤ) :
    Measurable (fun p : ℝ × (ℝ × Plane) => modeProfile η d l N m p.1 p.2) := by
  classical
  by_cases hm : m = 0
  · simp only [modeProfile, hm, ↓reduceIte, measurable_const]
  · simp only [modeProfile, hm, ↓reduceIte]
    have ht : Measurable (fun p : ℝ × (ℝ × Plane) =>
        pastExp (N * ‖angularFrequency l m‖ ^ 2 / 2) p.1 p.2.1) := (measurable_pastExp (N * ‖angularFrequency l m‖ ^ 2 / 2)).comp
      (measurable_fst.prodMk measurable_snd.fst)
    exact ((Complex.continuous_ofReal.measurable.comp ht).mul_const _).mul
      ((continuous_character _).measurable.comp measurable_snd.snd)

public theorem modeProfile_bound (η : Mollifier) (d : ℝ) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {N : ℝ} (hN : 0 < N)
    (m : Fin 2 → ℤ) (t : ℝ) (p : ℝ × Plane) :
    ‖modeProfile η d l N m t p‖ ≤
      |cutoffCoefficient η d l m| * pastExp (N * (2 * Real.pi / l.toReal) ^ 2 / 2) t p.1 := by
  classical
  by_cases hm : m = 0
  · simp only [modeProfile, hm, ↓reduceIte, norm_zero]
    exact mul_nonneg (abs_nonneg _) (pastExp_nonneg _ _ _)
  · have hh := frequency_norm_lower hl hlt hm
    have hl' := ENNReal.toReal_pos hl.ne' hlt.ne
    have hk : N * (2 * Real.pi / l.toReal) ^ 2 / 2 ≤ N * ‖angularFrequency l m‖ ^ 2 / 2 := by
      gcongr
    have hv : pastExp (N * ‖angularFrequency l m‖ ^ 2 / 2) t p.1 ≤
        pastExp (N * (2 * Real.pi / l.toReal) ^ 2 / 2) t p.1 := by
      by_cases hp : p.1 < t
      · simp only [pastExp, hp, ↓reduceIte, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hk) (sub_nonneg.mpr hp.le)
      · simp only [pastExp, hp, ↓reduceIte, le_refl]
    simp only [modeProfile, hm, ↓reduceIte, norm_mul, norm_character, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pastExp_nonneg _ _ _), Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

public theorem modeProfile_memLp (η : Mollifier) (d : ℝ) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {N : ℝ} (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) :
    MemLp (modeProfile η d l N m t) 2 (spaceTimeMeasure l) := by
  have hl' := ENNReal.toReal_pos hl.ne' hlt.ne
  obtain ⟨H, _⟩ := pastExp_memLp (l := l) hl hlt
    (show 0 < N * (2 * Real.pi / l.toReal) ^ 2 / 2 by positivity) t
  have hm : Measurable (modeProfile η d l N m t) :=
    (measurable_modeProfile η d l N m).comp (measurable_const.prodMk measurable_id)
  exact (H.const_mul |cutoffCoefficient η d l m|).of_le hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pastExp_nonneg _ _ _))]
      exact modeProfile_bound η d hl hlt hN m t p)

/-- Resolving the two spatial arguments into the mode character and its test. -/
public theorem profile_hasSum (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {N : ℝ} (hN : 0 < N)
    (t : ℝ) (x : Plane) (p : ℝ × Plane) :
    HasSum (fun m => modeProfile η d l N m t p * character (angularFrequency l m) x)
      (stationaryHeatProfile η d l N t x p : ℂ) := by
  classical
  by_cases hp : p.1 < t
  · rw [stationaryHeatProfile, ite_eq_left hp]
    refine (centered_heat_hasSum η hd hd₁ hl hlt (mul_pos hN (sub_pos.mpr hp))
      (x - p.2)).congr_fun fun m => ?_
    by_cases hm : m = 0
    · simp [modeProfile, hm]
    · simp only [modeProfile, pastExp, hm, hp, ↓reduceIte, character_sub]
      have he : -(N * (t - p.1)) * ‖angularFrequency l m‖ ^ 2 / 2 =
          -(N * ‖angularFrequency l m‖ ^ 2 / 2) * (t - p.1) := by ring
      rw [he]
      ring
  · simp [stationaryHeatProfile, modeProfile, pastExp, hp]

public theorem measurable_profile (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {N : ℝ} (hN : 0 < N) (x : Plane) :
    Measurable (fun p : ℝ × (ℝ × Plane) => stationaryHeatProfile η d l N p.1 x p.2) := by
  have he (p : ℝ × (ℝ × Plane)) : stationaryHeatProfile η d l N p.1 x p.2 =
      (∑' m, modeProfile η d l N m p.1 p.2 * character (angularFrequency l m) x).re := by
    rw [(profile_hasSum η hd hd₁ hl hlt hN p.1 x p.2).tsum_eq, Complex.ofReal_re]
  simp_rw [he]
  exact Complex.continuous_re.measurable.comp
    (Measurable.tsum fun m => (measurable_modeProfile η d l N m).mul_const _)

public theorem profile_memLp (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {N : ℝ} (hN : 0 < N) (t : ℝ) (x : Plane) :
    MemLp (stationaryHeatProfile η d l N t x) 2 (spaceTimeMeasure l) := by
  have hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hl' := ENNReal.toReal_pos hl₀.ne' hlt.ne
  let a := N * (2 * Real.pi / l.toReal) ^ 2 / 2
  obtain ⟨H, _⟩ := pastExp_memLp hl₀ hlt (show 0 < a by dsimp only [a]; positivity) t
  let c (m : Fin 2 → ℤ) := |cutoffCoefficient η d l m|
  have hc : Summable c := by
    simpa only [c, pow_zero, one_mul] using summable_cutoff η hd hl₀ hlt 0
  have hm : Measurable (stationaryHeatProfile η d l N t x) :=
    (measurable_profile η hd hd₁ hl hlt hN x).comp (measurable_const.prodMk measurable_id)
  refine (H.const_mul (∑' m, c m)).of_le hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (tsum_nonneg (fun _ => abs_nonneg _)) (pastExp_nonneg _ _ _))]
  let F (m : Fin 2 → ℤ) := modeProfile η d l N m t p * character (angularFrequency l m) x
  have hb (m : Fin 2 → ℤ) : ‖F m‖ ≤ c m * pastExp a t p.1 := by
    simpa only [F, norm_mul, norm_character, mul_one] using modeProfile_bound η d hl₀ hlt hN m t p
  have hsum : Summable (fun m => ‖F m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hc.mul_right _)
  have he : (∑' m, F m) = (stationaryHeatProfile η d l N t x p : ℂ) :=
    (profile_hasSum η hd hd₁ hl hlt hN t x p).tsum_eq
  rw [← Complex.norm_real, ← he]
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hb (hc.mul_right _)).trans_eq tsum_mul_right)

end KPZ.Foundations.LinearField
