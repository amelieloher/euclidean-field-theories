module

public import Phi44.Proofs.S12.OneForm.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Approximation in Lebesgue (L^2) by convolution with normalized smooth bumps. -/

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X]

private theorem convexSquareNorm : ConvexOn ℝ (univ : Set ℂ) (fun z => ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have he (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [he, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  have hid : s * (x.re ^ 2 + x.im ^ 2) + t * (y.re ^ 2 + y.im ^ 2) -
      ((s * x.re + t * y.re) ^ 2 + (s * x.im + t * y.im) ^ 2) =
      s * t * ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) := by
    linear_combination
      ((s * (x.re ^ 2 + x.im ^ 2) + t * (y.re ^ 2 + y.im ^ 2))) * (-hst)
  exact sub_nonneg.mp (hid.ge.trans' (by positivity))

private theorem mollifyJensen (b : ContDiffBump (0 : X → ℝ)) {a : (X → ℝ) → ℂ}
    (ha : LocallyIntegrable a volume) {r : (X → ℝ) → ℝ}
    (hr : LocallyIntegrable r volume) (hbound : ∀ᵐ y ∂(volume : Measure (X → ℝ)), ‖a y‖ ^ 2 ≤ r y)
    (z : X → ℝ) :
    ‖mollify (b.normed volume) a z‖ ^ 2 ≤
      ((b.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] r) z := by
  let k := b.normed volume
  let w : (X → ℝ) → ℝ≥0 := fun y => ⟨k y, b.nonneg_normed y⟩
  let ν := (volume : Measure (X → ℝ)).withDensity fun y => (w y : ℝ≥0∞)
  have hw : Measurable w := b.continuous_normed.measurable.subtype_mk
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (volume : Measure (X → ℝ)).withDensity (fun y => (w y : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ = ∫⁻ y, ‖k y‖ₑ := lintegral_congr fun y => by
        rw [Real.enorm_of_nonneg (b.nonneg_normed y)]
        exact (ENNReal.ofReal_coe_nnreal (p := w y)).symm
      _ = ENNReal.ofReal (∫ y, ‖k y‖) := (ofReal_integral_norm_eq_lintegral_enorm
        (b.integrable_normed (μ := volume))).symm
      _ = 1 := by
        simp_rw [show ∀ y, ‖k y‖ = b.normed volume y from
          fun y => Real.norm_of_nonneg (b.nonneg_normed y)]
        rw [b.integral_normed, ENNReal.ofReal_one]
  let A := fun y => a (z - y)
  let R := fun y => r (z - y)
  have hi : Integrable A ν := (integrable_withDensity_iff_integrable_smul hw).mpr
    (b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.continuous_normed ha z)
  have hj : Integrable R ν := (integrable_withDensity_iff_integrable_smul hw).mpr
    (b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.continuous_normed hr z)
  have hq : ∀ᵐ y ∂ν, ‖A y‖ ^ 2 ≤ R y :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure (X → ℝ)) z).ae hbound)
  have hsq : Integrable (fun y => ‖A y‖ ^ 2) ν := hj.mono'
    (hi.aestronglyMeasurable.norm.pow _) (hq.mono fun y hy => by
      rwa [Real.norm_of_nonneg (sq_nonneg ‖A y‖)])
  have h := convexSquareNorm.map_integral_le (continuous_norm.pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) hi hsq
  calc
    _ = ‖∫ y, A y ∂ν‖ ^ 2 := by
      rw [integral_withDensity_eq_integral_smul hw, mollify, convolution_def]
      rfl
    _ ≤ ∫ y, ‖A y‖ ^ 2 ∂ν := h
    _ ≤ ∫ y, R y ∂ν := integral_mono_ae hsq hj hq
    _ = _ := by
      rw [integral_withDensity_eq_integral_smul hw, convolution_def]
      rfl

theorem mollifyContract (b : ContDiffBump (0 : X → ℝ)) {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 volume) :
    MemLp (mollify (b.normed volume) a) 2 volume ∧
      (∫ z, ‖mollify (b.normed volume) a z‖ ^ 2) ≤ ∫ z, ‖a z‖ ^ 2 := by
  let r := fun y => ‖a y‖ ^ 2
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi : Integrable r volume := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hj := b.integrable_normed.integrable_convolution L hi
  have hs : AEStronglyMeasurable (mollify (b.normed volume) a) volume :=
    (mollifySmooth (b.contDiff_normed (μ := volume)) b.hasCompactSupport_normed
    (ha.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
  have hle z := mollifyJensen b (ha.locallyIntegrable (by norm_num)) hi.locallyIntegrable
    (ae_of_all _ fun _ => le_rfl) z
  have hk := hj.mono' (hs.norm.pow (2 : ℕ)) (ae_of_all _ fun z => by
    change ‖‖mollify (b.normed volume) a z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hs).mpr hk, (integral_mono hk hj hle).trans_eq ?_⟩
  rw [integral_convolution L b.integrable_normed hi, b.integral_normed]
  exact one_smul ℝ _

@[expose] noncomputable def mollifier (n : ℕ) : ContDiffBump (0 : X → ℝ) :=
  ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by linarith only [show (0 : ℝ) ≤ n by positivity])⟩

private theorem mollifyAE {a : (X → ℝ) → ℂ} (ha : LocallyIntegrable a volume) :
    ∀ᵐ z ∂(volume : Measure (X → ℝ)),
      Tendsto (fun n => mollify ((mollifier n).normed volume) a z) atTop (𝓝 (a z)) := by
  let φ : ℕ → ContDiffBump (0 : X → ℝ) := fun n => mollifier n
  have hrs : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa only [φ, mollifier, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
    refine Eventually.of_forall fun n => ?_
    change ((n : ℝ) + 1)⁻¹ ≤ 2 * (2 * ((n : ℝ) + 1))⁻¹
    field_simp
    exact le_rfl
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (X → ℝ))) hrs hr ha

theorem ofRealIntegralSq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℂ} (ha : MemLp a 2 μ) :
    ENNReal.ofReal (∫ z, ‖a z‖ ^ 2 ∂μ) = ∫⁻ z, ‖a z‖ₑ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have he (z : α) : ‖‖a z‖ ^ 2‖ₑ = ‖a z‖ₑ ^ 2 := by
    rw [Real.enorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h := ofReal_integral_norm_eq_lintegral_enorm hi
  simpa only [Real.norm_of_nonneg (sq_nonneg _), he] using h

/-- Almost everywhere convergence and the (L^2) contraction give strong convergence,
by Fatou's lemma applied to the parallelogram identity. -/
theorem mollifyL2 {a : (X → ℝ) → ℂ} (ha : MemLp a 2 volume) :
    Tendsto (fun n => ∫ z, ‖mollify ((mollifier n).normed volume) a z - a z‖ ^ 2)
      atTop (𝓝 0) := by
  let f := fun n => mollify ((mollifier n).normed volume) a
  let J := ∫ z, ‖a z‖ ^ 2
  have hmem (n : ℕ) : MemLp (f n) 2 volume := (mollifyContract (mollifier n) ha).1
  have hcontract (n : ℕ) : (∫ z, ‖f n z‖ ^ 2) ≤ J := (mollifyContract (mollifier n) ha).2
  have hsq {f : (X → ℝ) → ℂ} (hf : MemLp f 2 volume) :
      Integrable (fun z => ‖f z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let P := fun n => ∫ z, ‖f n z + a z‖ ^ 2
  let D := fun n => ∫ z, ‖f n z - a z‖ ^ 2
  have hpar (n : ℕ) : P n + D n ≤ 4 * J := by
    change (∫ z, ‖f n z + a z‖ ^ 2) + (∫ z, ‖f n z - a z‖ ^ 2) ≤ _
    have hi : Integrable (fun z => ‖f n z + a z‖ ^ 2) volume := hsq ((hmem n).add ha)
    have hj : Integrable (fun z => ‖f n z - a z‖ ^ 2) volume := hsq ((hmem n).sub ha)
    rw [← integral_add hi hj]
    have he (z : X → ℝ) : ‖f n z + a z‖ ^ 2 + ‖f n z - a z‖ ^ 2 =
        2 * ‖f n z‖ ^ 2 + 2 * ‖a z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [he]
    rw [integral_add ((hsq (hmem n)).const_mul _) ((hsq ha).const_mul _),
      integral_const_mul, integral_const_mul]
    linarith only [hcontract n]
  have hp : ENNReal.ofReal (4 * J) ≤ liminf (fun n => ENNReal.ofReal (P n)) atTop := by
    have hlim : ∀ᵐ z ∂(volume : Measure (X → ℝ)), Tendsto
        (fun n => ‖f n z + a z‖ₑ ^ 2) atTop (𝓝 (‖a z + a z‖ₑ ^ 2)) := by
      filter_upwards [mollifyAE (ha.locallyIntegrable (by norm_num))] with z hz
      exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        (hz.add tendsto_const_nhds).enorm)
    have hf := (lintegral_liminf_le' (u := atTop) (fun n =>
      ((hmem n).add ha).aestronglyMeasurable.enorm.pow_const (2 : ℕ)))
    change (∫⁻ z, liminf (fun n => ‖f n z + a z‖ₑ ^ 2) atTop) ≤
      liminf (fun n => ∫⁻ z, ‖f n z + a z‖ₑ ^ 2) atTop at hf
    rw [← lintegral_congr_ae (hlim.mono fun _ hz => hz.liminf_eq.symm)] at hf
    have he : (∫ z, ‖a z + a z‖ ^ 2) = 4 * J := by
      have hh (z : X → ℝ) : ‖a z + a z‖ ^ 2 = 4 * ‖a z‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
        ring
      simp_rw [hh, integral_const_mul, J]
    have hp₀ : (∫⁻ z, ‖a z + a z‖ₑ ^ 2) = ENNReal.ofReal (4 * J) := by
      trans ENNReal.ofReal (∫ z, ‖a z + a z‖ ^ 2)
      · exact (ofRealIntegralSq (ha.add ha)).symm
      · rw [he]
    have hp₁ (n : ℕ) : (∫⁻ z, ‖f n z + a z‖ₑ ^ 2) = ENNReal.ofReal (P n) :=
      (ofRealIntegralSq ((hmem n).add ha)).symm
    simpa only [hp₀, hp₁] using hf
  change Tendsto D atTop (𝓝 0)
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (integral_nonneg fun _ => sq_nonneg _),
    fun ε hε => ?_⟩
  by_cases h : 4 * J < ε
  · exact Eventually.of_forall fun n => (show D n ≤ 4 * J from
      le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (hpar n)).trans_lt h
  · have hε' : 0 ≤ 4 * J - ε := sub_nonneg.mpr (le_of_not_gt h)
    have hstrict : ENNReal.ofReal (4 * J - ε) < ENNReal.ofReal (4 * J) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hε, hε'])).mpr (by linarith only [hε])
    filter_upwards [eventually_lt_of_lt_liminf (hstrict.trans_le hp)] with n hn
    have he := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε').mp hn
    linarith only [hpar n, he]

end Phi44.Proofs.OneForm
