module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Squared norms and the form-resolvent estimate at line 4433 -/

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.CBound

variable {ι : Type} {μ : Measure (ι → ℝ)}

private theorem integral_norm_sq {f : (ι → ℝ) → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

public theorem memLp_of_sqNorm {f : (ι → ℝ) → ℂ} (hf : AEStronglyMeasurable f μ)
    (h : sqNorm μ f < ∞) : MemLp f 2 μ := by
  rw [memLp_iff]
  refine lt_top_iff_ne_top.mpr fun ht => ?_
  have he := integral_norm_sq hf
  rw [ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact h.ne he.symm

public theorem sqNorm_eq {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    sqNorm μ f = ENNReal.ofReal (lpNorm f 2 μ ^ 2) := by
  unfold sqNorm
  rw [← integral_norm_sq hf.aestronglyMeasurable, ENNReal.ofReal_pow lpNorm_nonneg,
    ofReal_lpNorm hf]

public theorem lpNorm_le_of_sqNorm {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a)
    (h : sqNorm μ f ≤ ENNReal.ofReal (a ^ 2)) : lpNorm f 2 μ ≤ a := by
  rw [sqNorm_eq hf, ENNReal.ofReal_le_ofReal_iff (sq_nonneg a)] at h
  exact (pow_le_pow_iff_left₀ (lpNorm_nonneg) ha (by decide : 2 ≠ 0)).mp h

private theorem scalar_inner {ι : Type} {ν : Measure (ι → ℝ)} {f z : (ι → ℝ) → ℂ}
    (hf : MemLp f 2 ν) (hz : MemLp z 2 ν) : ⟪hf.toLp f, hz.toLp z⟫_ℂ = l2Inner ν f z := by
  rw [L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hz.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

private theorem grad_inner_nonneg {ι : Type} [Fintype ι] {ν : Measure (ι → ℝ)}
    {v : (ι → ℝ) → ι → ℂ} (hv : ∀ i, MemLp (fun φ => v φ i) 2 ν) :
    0 ≤ (l2InnerField ν v v).re := by
  have h : MemLp (fun φ => (WithLp.toLp 2 (v φ) : EuclideanSpace ℂ ι)) 2 ν :=
    MemLp.of_eval_piLp hv
  have he : ⟪h.toLp _, h.toLp _⟫_ℂ = l2InnerField ν v v := by
    rw [L2.inner_def, l2InnerField]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with φ hφ
    rw [hφ, PiLp.inner_apply]
    simp only [RCLike.inner_apply, mul_comm]
  rw [← he]
  exact (show 0 ≤ ‖h.toLp _‖ ^ 2 from sq_nonneg _).trans_eq
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

public theorem form_norm {ι : Type} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℝ)}
    {S : Set ((ι → ℝ) → ℂ)} {s : ℝ} (_hs : 0 < s) {z f : (ι → ℝ) → ℂ}
    {v : (ι → ℝ) → ι → ℂ} (h : IsFormResolvent ν S s z f v) :
    s * lpNorm f 2 ν ≤ lpNorm z 2 ν := by
  obtain ⟨hz, hfS, hf, he⟩ := h
  have htest := he f v hfS hf
  have hpos := grad_inner_nonneg hf.2.1
  have hfm : MemLp f 2 ν := hf.1
  have hre : (⟪hfm.toLp f, hfm.toLp f⟫_ℂ).re = ‖hfm.toLp f‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have htest' := congrArg Complex.re htest
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← scalar_inner hfm hfm, hre, ← scalar_inner hfm hz] at htest'
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm (hfm.toLp f) (hz.toLp z))
  rw [← htest'] at hb
  have ha : s * ‖hfm.toLp f‖ ≤ ‖hz.toLp z‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (hfm.toLp f)) with h0 | hp
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ hp
      nlinarith only [hb, hpos]
  rwa [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfm.coeFn_toLp,
    eLpNorm_congr_ae hz.coeFn_toLp, toReal_eLpNorm, toReal_eLpNorm] at ha

private theorem enorm_sq_le (a b : ℂ) : ‖a‖ₑ ^ 2 ≤ 2 * ‖a - b‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have ht : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a - b) b
  have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have he : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith only [hh, sq_nonneg (‖a - b‖ - ‖b‖)]
  have he' := ENNReal.ofReal_le_ofReal he
  simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖a - b‖ ^ 2)
    (by positivity : 0 ≤ 2 * ‖b‖ ^ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat] using he'

/-- Integrating the squared triangle inequality with the two marginals of the reverse chain. -/
public theorem joint_sq_bound {κ : Type} {ν : Measure (κ → ℝ)}
    {K : (κ → ℝ) → Measure (ι → ℝ)} (hK : Measurable K) (hp : ∀ y, IsProbabilityMeasure (K y))
    {u : (ι → ℝ) → ℂ} {v : (κ → ℝ) → ℂ} (hv : AEStronglyMeasurable v ν) :
    sqNorm (ν.bind K) u ≤
      2 * (∫⁻ y, ∫⁻ x, ‖u x - v y‖ₑ ^ 2 ∂K y ∂ν) + 2 * sqNorm ν v := by
  unfold sqNorm
  refine (Measure.lintegral_bind_le _ _ hK.aemeasurable).trans ?_
  have hpoint (y : κ → ℝ) : (∫⁻ x, ‖u x‖ₑ ^ 2 ∂K y) ≤
      2 * (∫⁻ x, ‖u x - v y‖ₑ ^ 2 ∂K y) + 2 * ‖v y‖ₑ ^ 2 := by
    let := hp y
    refine (lintegral_mono fun x => enorm_sq_le (u x) (v y)).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ (by norm_num)]
  refine (lintegral_mono hpoint).trans ?_
  have hme : AEMeasurable (fun y => (2 : ℝ≥0∞) * ‖v y‖ₑ ^ 2) ν :=
    aemeasurable_const.mul (hv.aemeasurable.enorm.pow_const 2)
  rw [lintegral_add_right' _ hme,
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

end Phi44.Proofs.CBound
