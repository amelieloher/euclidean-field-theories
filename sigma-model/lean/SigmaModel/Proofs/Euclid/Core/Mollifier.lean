module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth approximation in Lebesgue square norm (P2:L2491–2493)

Adapted from the formalization of the four-dimensional model, lean/Phi44/Proofs/S12/OneForm/Approximation.lean and
lean/Phi44/Proofs/S12/OneForm/Convolution.lean. We use real scalar functions and arbitrary finite dimensional
real normed spaces.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution Pointwise

namespace SigmaModel.EuclidCore

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- A shrinking family of normalized smoothing kernels. -/
@[expose] def mollifier (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by linarith only [show (0 : ℝ) ≤ n by positivity])⟩

@[expose] def mollify (n : ℕ) (f : E → ℝ) : E → ℝ :=
  (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private theorem square_jensen (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (hs : LocallyIntegrable (fun y => f y ^ 2) volume)
    (z : E) :
    ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z) ^ 2 ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => f y ^ 2)) z := by
  let k := φ.normed (volume : Measure E)
  let w : E → ℝ≥0 := fun y => ⟨k y, φ.nonneg_normed y⟩
  let ν := (volume : Measure E).withDensity fun y => (w y : ℝ≥0∞)
  have hw : Measurable w := φ.continuous_normed.measurable.subtype_mk
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (volume : Measure E).withDensity (fun y => (w y : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ = ∫⁻ y, ‖k y‖ₑ := lintegral_congr fun y => by
        rw [Real.enorm_of_nonneg (φ.nonneg_normed y)]
        exact (ENNReal.ofReal_coe_nnreal (p := w y)).symm
      _ = ENNReal.ofReal (∫ y, ‖k y‖) := (ofReal_integral_norm_eq_lintegral_enorm
        (φ.integrable_normed (μ := volume))).symm
      _ = 1 := by
        simp_rw [show ∀ y, ‖k y‖ = φ.normed volume y from
          fun y => Real.norm_of_nonneg (φ.nonneg_normed y)]
        rw [φ.integral_normed, ENNReal.ofReal_one]
  let A := fun y => f (z - y)
  have hi : Integrable A ν := (integrable_withDensity_iff_integrable_smul hw).mpr
    (φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.continuous_normed hf z)
  have hj : Integrable (fun y => A y ^ 2) ν :=
    (integrable_withDensity_iff_integrable_smul hw).mpr
      (φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed hs z)
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    hi hj
  change (∫ y, A y ∂(volume : Measure E).withDensity (fun y => (w y : ℝ≥0∞))) ^ 2 ≤
    ∫ y, A y ^ 2 ∂(volume : Measure E).withDensity (fun y => (w y : ℝ≥0∞)) at h
  rw [integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw] at h
  exact h

/-- Normalized convolution is an L² contraction. -/
theorem mollify_contract (n : ℕ) {f : E → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mollify n f) 2 volume ∧
      (∫ z, mollify n f z ^ 2) ≤ ∫ z, f z ^ 2 := by
  let φ : ContDiffBump (0 : E) := mollifier n
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hj := φ.integrable_normed.integrable_convolution L hi
  have hs : AEStronglyMeasurable (mollify n f) volume :=
    (φ.hasCompactSupport_normed.contDiff_convolution_left (n := 0) L φ.contDiff_normed
      (hf.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
  have hle z := square_jensen φ (hf.locallyIntegrable (by norm_num)) hi.locallyIntegrable z
  have hk : Integrable (fun z => mollify n f z ^ 2) volume :=
    hj.mono' (hs.pow (2 : ℕ)) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle z)
  refine ⟨(memLp_two_iff_integrable_sq hs).mpr hk, (integral_mono hk hj hle).trans_eq ?_⟩
  rw [integral_convolution L φ.integrable_normed hi, φ.integral_normed]
  exact one_smul ℝ _

private theorem mollify_ae {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂(volume : Measure E), Tendsto (fun n => mollify n f z) atTop (𝓝 (f z)) := by
  have hrs : Tendsto (fun n => (mollifier (E := E) n).rOut) atTop (𝓝 0) := by
    simpa only [mollifier, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr : ∀ᶠ n in atTop, (mollifier (E := E) n).rOut ≤ 2 * (mollifier (E := E) n).rIn := by
    refine Eventually.of_forall fun n => ?_
    change ((n : ℝ) + 1)⁻¹ ≤ 2 * (2 * ((n : ℝ) + 1))⁻¹
    field_simp
    exact le_rfl
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrs hr hf

/-- The square integral of a real L² function equals the square of its real L² norm. -/
theorem lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, pow_two]

private theorem ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (∫ z, f z ^ 2 ∂μ) = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have he z : ‖f z ^ 2‖ₑ = ‖f z‖ₑ ^ 2 := by
    rw [Real.enorm_of_nonneg (sq_nonneg _), ← sq_abs (f z), ENNReal.ofReal_pow (abs_nonneg _)]
    rw [← Real.norm_eq_abs, ofReal_norm]
  simpa only [Real.norm_of_nonneg (sq_nonneg _), he] using
    ofReal_integral_norm_eq_lintegral_enorm hi

/-- Shrinking normalized convolution converges strongly in L². -/
theorem mollify_l2 {f : E → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ z, (mollify n f z - f z) ^ 2) atTop (𝓝 0) := by
  let F := fun n => mollify n f
  let J := ∫ z, f z ^ 2
  have hm n := (mollify_contract n hf).1
  have hc n := (mollify_contract n hf).2
  have hsq {a : E → ℝ} (ha : MemLp a 2 volume) :
      Integrable (fun z => a z ^ 2) volume :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  let P := fun n => ∫ z, (F n z + f z) ^ 2
  let D := fun n => ∫ z, (F n z - f z) ^ 2
  have hpar n : P n + D n ≤ 4 * J := by
    change (∫ z, (F n z + f z) ^ 2) + (∫ z, (F n z - f z) ^ 2) ≤ _
    have hi : Integrable (fun z => (F n z + f z) ^ 2) volume := hsq ((hm n).add hf)
    have hd : Integrable (fun z => (F n z - f z) ^ 2) volume := hsq ((hm n).sub hf)
    rw [← integral_add hi hd]
    have he (z : E) : (F n z + f z) ^ 2 + (F n z - f z) ^ 2 =
        2 * F n z ^ 2 + 2 * f z ^ 2 := by ring
    simp_rw [he]
    rw [integral_add ((hsq (hm n)).const_mul _) ((hsq hf).const_mul _),
      integral_const_mul, integral_const_mul]
    linarith only [hc n]
  have hp : ENNReal.ofReal (4 * J) ≤ liminf (fun n => ENNReal.ofReal (P n)) atTop := by
    have hlim : ∀ᵐ z ∂(volume : Measure E), Tendsto
        (fun n => ‖F n z + f z‖ₑ ^ 2) atTop (𝓝 (‖f z + f z‖ₑ ^ 2)) := by
      filter_upwards [mollify_ae (hf.locallyIntegrable (by norm_num))] with z hz
      exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        (hz.add tendsto_const_nhds).enorm)
    have hfat := lintegral_liminf_le' (u := atTop) (fun n =>
      ((hm n).add hf).aestronglyMeasurable.enorm.pow_const (2 : ℕ))
    change (∫⁻ z, liminf (fun n => ‖F n z + f z‖ₑ ^ 2) atTop) ≤
      liminf (fun n => ∫⁻ z, ‖F n z + f z‖ₑ ^ 2) atTop at hfat
    rw [← lintegral_congr_ae (hlim.mono fun _ hz => hz.liminf_eq.symm)] at hfat
    have hp₀ : (∫⁻ z, ‖f z + f z‖ₑ ^ 2) = ENNReal.ofReal (4 * J) := by
      change (∫⁻ z, ‖(f + f) z‖ₑ ^ 2) = _
      rw [← ofReal_integral_sq (hf.add hf)]
      simp only [Pi.add_apply]
      simp_rw [show ∀ z, (f z + f z) ^ 2 = 4 * f z ^ 2 from fun z => by ring]
      rw [integral_const_mul]
    have hp₁ n : (∫⁻ z, ‖F n z + f z‖ₑ ^ 2) = ENNReal.ofReal (P n) :=
      (ofReal_integral_sq ((hm n).add hf)).symm
    simpa only [hp₀, hp₁] using hfat
  change Tendsto D atTop (𝓝 0)
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le
    (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
  by_cases h : 4 * J < ε
  · exact Eventually.of_forall fun n => (show D n ≤ 4 * J from
      le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (hpar n)).trans_lt h
  · have hε' : 0 ≤ 4 * J - ε := sub_nonneg.mpr (le_of_not_gt h)
    have hstrict : ENNReal.ofReal (4 * J - ε) < ENNReal.ofReal (4 * J) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hε, hε'])).mpr (by linarith only [hε])
    filter_upwards [eventually_lt_of_lt_liminf (hstrict.trans_le hp)] with n hn
    have he := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε').mp hn
    linarith only [hpar n, he]

/-- Smooth compact kernels differentiate convolution of locally integrable data. -/
theorem mollify_smooth (n : ℕ) {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify n f) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifier n).contDiff_normed hf

/-- Convolution only enlarges the support by a ball of radius at most one. -/
theorem mollify_support (n : ℕ) {f : E → ℝ} :
    Function.support (mollify n f) ⊆ Metric.closedBall (0 : E) 1 + tsupport f := by
  have hr : (mollifier (E := E) n).rOut ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hb : Function.support ((mollifier (E := E) n).normed volume) ⊆
      Metric.closedBall 0 1 := by
    rw [ContDiffBump.support_normed_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr)
  exact (support_convolution_subset _).trans (add_subset_add hb (subset_tsupport f))

/-- A distributional directional derivative commutes with normalized convolution.
The derivative is specified by compactly supported smooth scalar tests. -/
theorem mollify_direction (n : ℕ) {f g : E → ℝ} (hf : LocallyIntegrable f volume)
    (v : E)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      (∫ y, g y * ψ y) = -(∫ y, f y * fderiv ℝ ψ y v)) (z : E) :
    fderiv ℝ (mollify n f) z v = mollify n g z := by
  let ρ := (mollifier (E := E) n).normed volume
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ := (mollifier n).contDiff_normed
  have hρc : HasCompactSupport ρ := (mollifier n).hasCompactSupport_normed
  let ψ := fun y : E => ρ (z - y)
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hρc.comp_homeomorph (Homeomorph.subLeft z)
  have hd := hρc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hf z
  have hi : Integrable (fun y => L.precompL E (fderiv ℝ ρ y) (f (z - y))) volume :=
    (hρc.fderiv ℝ).convolutionExists_left (L.precompL E)
      (hρ.continuous_fderiv (by simp)) hf z
  have heval :
      ((fderiv ℝ ρ ⋆[L.precompL E, volume] f) z) v =
        ((fun y => fderiv ℝ ρ y v) ⋆[L, volume] f) z := by
    rw [convolution_def, convolution_def]
    exact ContinuousLinearMap.integral_apply hi v
  change fderiv ℝ (ρ ⋆[L, volume] f) z v = _
  rw [hd.fderiv, heval]
  have hreflect (y : E) : fderiv ℝ ψ y v = -fderiv ℝ ρ (z - y) v := by
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) z y).sub (hasFDerivAt_id y)
    have he := (hρ.differentiable (by simp) (z - y)).hasFDerivAt.comp y hsub
    change fderiv ℝ (ρ ∘ (fun y => z - y)) y v = _
    rw [he.fderiv]
    simp
  have hh := hw ψ hψ hψc
  simp_rw [hreflect, mul_neg, integral_neg, neg_neg] at hh
  change _ = (ρ ⋆[L, volume] g) z
  rw [convolution_eq_swap, convolution_eq_swap]
  simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm] using hh.symm

end

end SigmaModel.EuclidCore
