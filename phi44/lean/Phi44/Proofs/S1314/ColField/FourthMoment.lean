module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S1314.ColField.Sobolev
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Fourth-moment contraction for the scalar resolvent

The contraction at paper line 5209 follows directly from the weak
equation using a bounded-derivative truncation of the cubic test.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Phi44.Proofs.ColField

private noncomputable def clippedCubic (t : ℝ) (z : ℂ) : ℂ :=
  (Complex.normSq z / (1 + t * Complex.normSq z) : ℝ) • z

private theorem clippedCubic_contDiff {t : ℝ} (ht : 0 < t) : ContDiff ℝ 1 (clippedCubic t) := by
  have hn : ContDiff ℝ 1 Complex.normSq := by
    change ContDiff ℝ 1 (fun z : ℂ => z.re * z.re + z.im * z.im)
    have hr : ContDiff ℝ 1 Complex.reCLM := Complex.reCLM.contDiff
    have hi : ContDiff ℝ 1 Complex.imCLM := Complex.imCLM.contDiff
    exact (hr.mul hr).add (hi.mul hi)
  have hc : ContDiff ℝ 1 (fun z : ℂ => 1 + t * Complex.normSq z) :=
    contDiff_const.add (contDiff_const.mul hn)
  have hz (z : ℂ) : 1 + t * Complex.normSq z ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (Complex.normSq_nonneg z))).ne'
  exact (hn.div hc hz).smul contDiff_id

private theorem normSq_hasFDerivAt (z : ℂ) :
    HasFDerivAt Complex.normSq
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have h := (hr.mul hr).add (hi.mul hi)
  convert h using 1
  · rfl
  · ext1 v
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring

private theorem clippedCubic_fderiv {t : ℝ} (ht : 0 < t) (z v : ℂ) :
    fderiv ℝ (clippedCubic t) z v =
      (Complex.normSq z / (1 + t * Complex.normSq z) : ℝ) • v +
        (2 * (conj z * v).re / (1 + t * Complex.normSq z) ^ 2 : ℝ) • z := by
  have hn := normSq_hasFDerivAt z
  have hden : 0 < 1 + t * Complex.normSq z := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg ht.le (Complex.normSq_nonneg z))
  have hscalar : HasDerivAt (fun r : ℝ => r / (1 + t * r))
      ((1 + t * Complex.normSq z) ^ 2)⁻¹ (Complex.normSq z) := by
    have hh := (hasDerivAt_id (Complex.normSq z)).fun_div
      (((hasDerivAt_id (Complex.normSq z)).const_mul t).const_add 1) hden.ne'
    convert hh using 1
    · rfl
    · change _ = (1 * (1 + t * Complex.normSq z) - Complex.normSq z * (t * 1)) / (1 + t * Complex.normSq z) ^ 2
      ring
  have hd := (hscalar.hasFDerivAt.comp z hn).smul (hasFDerivAt_id z)
  have he : (fun x : ℂ => (Complex.normSq x / (1 + t * Complex.normSq x) : ℝ) • x) =
      clippedCubic t := rfl
  change HasFDerivAt (fun x : ℂ => (Complex.normSq x / (1 + t * Complex.normSq x) : ℝ) • x) _ z at hd
  rw [← he, hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, id_eq]
  congr 1
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem clippedCubic_fderiv_nonneg {t : ℝ} (ht : 0 < t) (z v : ℂ) :
    0 ≤ (conj (fderiv ℝ (clippedCubic t) z v) * v).re := by
  rw [clippedCubic_fderiv ht]
  have h (r : ℝ) (w : ℂ) : (conj (r • w) * v).re = r * (conj w * v).re := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
    simp
  rw [map_add, add_mul, Complex.add_re, h, h, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hq := Complex.normSq_nonneg z
  exact add_nonneg (mul_nonneg (div_nonneg hq (by positivity)) (Complex.normSq_nonneg v)) (by
    have he (r d : ℝ) : 2 * r / d ^ 2 * r = 2 * r ^ 2 / d ^ 2 := by ring
    rw [he]
    positivity)

private theorem clippedCubic_fderiv_bound {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖fderiv ℝ (clippedCubic t) z‖ ≤ 3 / t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let q := Complex.normSq z
  have hq : 0 ≤ q := Complex.normSq_nonneg _
  have hd : 0 < 1 + t * q := by positivity
  have h₁ : q / (1 + t * q) ≤ 1 / t := by
    rw [div_le_div_iff₀ hd ht]
    linarith only
  have hr : |(conj z * v).re| ≤ ‖z‖ * ‖v‖ := by
    simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (conj z * v)
  have h₂ : (2 * q) / (1 + t * q) ^ 2 ≤ 2 / t := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) ht]
    nlinarith only [mul_nonneg ht.le hq, sq_nonneg (t * q)]
  rw [clippedCubic_fderiv ht]
  change ‖(q / (1 + t * q) : ℝ) • v + ((2 * (conj z * v).re / (1 + t * q) ^ 2 : ℝ) • z)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg hq hd.le), abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (sq_nonneg (1 + t * q))]
  calc
    _ ≤ (1 / t) * ‖v‖ + (2 * (‖z‖ * ‖v‖) / (1 + t * q) ^ 2) * ‖z‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) (sq_nonneg _))
          (norm_nonneg _))
    _ = (1 / t) * ‖v‖ + ((2 * q) / (1 + t * q) ^ 2) * ‖v‖ := by
      change _ = _ + ((2 * Complex.normSq z) / (1 + t * q) ^ 2) * ‖v‖
      rw [← Complex.sq_norm z]
      ring
    _ ≤ (3 / t) * ‖v‖ := by
      have hh := mul_le_mul_of_nonneg_right h₂ (norm_nonneg v)
      calc
        _ ≤ (1 / t) * ‖v‖ + (2 / t) * ‖v‖ := add_le_add_right hh _
        _ = _ := by ring

private theorem weighted_quartic_test {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {f u : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} {s : ℝ}
    (hs : 0 < s) (hu : IsWeakGenerator (gibbsLaw H) u G (fun x => s * (u x - f x)))
    (hf : MemLp f 4 (gibbsLaw H)) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2) ∂gibbsLaw H ≤ ∫ x, ‖f x‖ ^ 4 ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  let P := fun x => clippedCubic t (u x)
  let V := fun x i => fderiv ℝ (clippedCubic t) (u x) (G x i)
  have hp : IsWeakGrad μ P V :=
    weakGrad_chain hH hD (clippedCubic_contDiff ht) (by simp [clippedCubic])
      ⟨3 / t, by positivity⟩ (clippedCubic_fderiv_bound ht) hu.1
  have hf₂ : MemLp f 2 μ := hf.mono_exponent (by norm_num)
  have hq (x : X → ℝ) : (conj (P x) * u x).re = ‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2) := by
    simp only [P, clippedCubic, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.sq_norm]
    ring
  have hPf (x : X → ℝ) : (conj (P x) * f x).re ≤
      (‖f x‖ ^ 4 + 3 * (‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2))) / 4 := by
    have hd : 0 < 1 + t * ‖u x‖ ^ 2 := by positivity
    have h := Complex.re_le_norm (conj (P x) * f x)
    rw [norm_mul, Complex.norm_conj] at h
    have hy : 4 * (‖u x‖ ^ 3 * ‖f x‖) ≤ ‖f x‖ ^ 4 + 3 * ‖u x‖ ^ 4 := by
      nlinarith only [mul_nonneg (sq_nonneg (‖f x‖ - ‖u x‖))
        (show 0 ≤ ‖f x‖ ^ 2 + 2 * ‖f x‖ * ‖u x‖ + 3 * ‖u x‖ ^ 2 by positivity)]
    refine h.trans ?_
    have hnorm : ‖P x‖ * ‖f x‖ = (‖u x‖ ^ 3 * ‖f x‖) / (1 + t * ‖u x‖ ^ 2) := by
      simp only [P, clippedCubic, norm_smul, Real.norm_eq_abs, ← Complex.sq_norm]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
      ring
    rw [hnorm, div_le_iff₀ hd]
    have hn : 0 ≤ t * ‖u x‖ ^ 2 * ‖f x‖ ^ 4 := by positivity
    field_simp
    linarith only [hy, hn]
  have hiu := (OneForm.integrableInner hp.1 hu.1.1).re
  have hif := (OneForm.integrableInner hp.1 hf₂).re
  have hit : Integrable (fun x => ‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2)) μ :=
    hiu.congr (ae_of_all _ hq)
  have hif₄ : Integrable (fun x => ‖f x‖ ^ 4) μ := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at h
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using h
  have hT := congrArg Complex.re (hu.2.2 P V hp)
  have hleft : 0 ≤ (l2InnerField μ V G).re := by
    unfold l2InnerField
    have hi := integrable_finsetSum Finset.univ fun i _ =>
      OneForm.integrableInner (hp.2.1 i) (hu.1.2.1 i)
    rw [show (∫ x, ∑ i, conj (V x i) * G x i ∂μ).re =
      ∫ x, (∑ i, conj (V x i) * G x i).re ∂μ from (integral_re hi).symm]
    exact integral_nonneg fun x => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => clippedCubic_fderiv_nonneg ht (u x) (G x i)
  have he : l2Inner μ P (fun x => s * (u x - f x)) =
      (s : ℂ) * (l2Inner μ P u - l2Inner μ P f) := by
    unfold l2Inner
    simp_rw [mul_left_comm (conj (P _))]
    rw [integral_const_mul]
    simp_rw [mul_sub]
    rw [integral_sub (OneForm.integrableInner hp.1 hu.1.1)
      (OneForm.integrableInner hp.1 hf₂), mul_sub]
  rw [he, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re] at hT
  have hint : (l2Inner μ P u).re ≤ (l2Inner μ P f).re := by
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (neg_nonneg.mp (hT ▸ hleft)) hs)
  change RCLike.re (l2Inner μ P u) ≤ RCLike.re (l2Inner μ P f) at hint
  rw [l2Inner, l2Inner, ← integral_re (OneForm.integrableInner hp.1 hu.1.1),
    ← integral_re (OneForm.integrableInner hp.1 hf₂)] at hint
  change (∫ x, (conj (P x) * u x).re ∂μ) ≤ ∫ x, (conj (P x) * f x).re ∂μ at hint
  simp_rw [hq] at hint
  have hib := integral_mono hif ((hif₄.add (hit.const_mul 3)).div_const 4) hPf
  change _ ≤ (∫ x, (‖f x‖ ^ 4 + 3 * (‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2))) / 4 ∂μ) at hib
  rw [integral_div, integral_add hif₄ (hit.const_mul 3), integral_const_mul] at hib
  change (∫ x, (conj (P x) * f x).re ∂μ) ≤ _ at hib
  change (∫ x, ‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2) ∂μ) ≤ ∫ x, ‖f x‖ ^ 4 ∂μ
  linarith only [hint, hib]

private theorem fourth_moment_of_truncations {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {u : Y → ℂ} (hu : MemLp u 2 μ) (B : ℝ)
    (hbound : ∀ t > (0 : ℝ), ∫ x, ‖u x‖ ^ 4 / (1 + t * ‖u x‖ ^ 2) ∂μ ≤ B) :
    MemLp u 4 μ ∧ ∫ x, ‖u x‖ ^ 4 ∂μ ≤ B := by
  let t (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let A (n : ℕ) (x : Y) := ‖u x‖ ^ 4 / (1 + t n * ‖u x‖ ^ 2)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ha (n : ℕ) (x : Y) : 0 ≤ A n x := by dsimp [A]; positivity
  have hA (n : ℕ) : AEStronglyMeasurable (A n) μ :=
    (hu.aestronglyMeasurable.norm.pow _).div₀
      (aestronglyMeasurable_const.add ((hu.aestronglyMeasurable.norm.pow _).const_mul _))
  have hi (n : ℕ) : Integrable (A n) μ := by
    refine ((OneForm.integrableNormSq hu).const_mul (t n)⁻¹).mono' (hA n) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (ha n x)]
      dsimp only [A]
      rw [div_le_iff₀ (by positivity)]
      have he := mul_inv_cancel₀ (ht n).ne'
      calc
        ‖u x‖ ^ 4 = (t n)⁻¹ * ‖u x‖ ^ 2 * (t n * ‖u x‖ ^ 2) := by
          rw [show (t n)⁻¹ * ‖u x‖ ^ 2 * (t n * ‖u x‖ ^ 2) =
            (t n * (t n)⁻¹) * ‖u x‖ ^ 4 by ring, he, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hseq : Tendsto t atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have htA (x : Y) : Tendsto (fun n => ENNReal.ofReal (A n x)) atTop
      (𝓝 (ENNReal.ofReal (‖u x‖ ^ 4))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (hseq.mul (tendsto_const_nhds (x := ‖u x‖ ^ 2)))
    rw [show (fun n => A n x) = (fun _ => ‖u x‖ ^ 4) / (fun n => 1 + t n * ‖u x‖ ^ 2) from rfl]
    simpa only [zero_mul, add_zero, div_one] using
      (tendsto_const_nhds (x := ‖u x‖ ^ 4)).div hden (by simp)
  have hle : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 4) ∂μ) ≤
      ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (A n x)) atTop ∂μ :=
        lintegral_congr fun x => (htA x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (A n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hA n).aemeasurable.ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le' ((Eventually.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (ha n))]
        exact ENNReal.ofReal_le_ofReal (hbound (t n) (ht n))).frequently)
  have he (x : Y) : ‖u x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (‖u x‖ ^ 4) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hm : MemLp u 4 μ := by
    rw [MemLp]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
    rw [ENNReal.toReal_ofNat]
    simp_rw [he]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hm, ?_⟩
  have hiu : Integrable (fun x => ‖u x‖ ^ 4) μ := by
    have h := hm.integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at h
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hiu (ae_of_all _ fun _ => by positivity)] at hle
  have hB : 0 ≤ B := (integral_nonneg (fun _ => by positivity : ∀ x : Y,
    0 ≤ ‖u x‖ ^ 4 / (1 + t 0 * ‖u x‖ ^ 2))).trans (hbound (t 0) (ht 0))
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle

/-- Fourth-moment contraction for a positive multiple of the scalar
resolvent, obtained by passing to the untruncated cubic test. -/
public theorem scalar_resolvent_fourth_moment {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {f u : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} {s : ℝ}
    (hs : 0 < s) (hu : IsWeakGenerator (gibbsLaw H) u G (fun x => s * (u x - f x)))
    (hf : MemLp f 4 (gibbsLaw H)) :
    MemLp u 4 (gibbsLaw H) ∧ ∫ x, ‖u x‖ ^ 4 ∂gibbsLaw H ≤ ∫ x, ‖f x‖ ^ 4 ∂gibbsLaw H := by
  exact fourth_moment_of_truncations hu.1.1 _ (fun t ht => weighted_quartic_test hH hD hs hu hf ht)

end Phi44.Proofs.ColField
