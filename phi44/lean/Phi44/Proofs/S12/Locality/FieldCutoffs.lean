module

public import Phi44.Defs.S12.Setup
public import Phi44.Proofs.S12.Locality.Differentiate
import Phi44.Proofs.S12.OneForm.Cutoff
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted integration by parts with field cutoffs

The scalar estimates used at paper line 4191 apply entry by entry once the
constant off-diagonal matrix entries are moved to the right-hand side.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate Topology

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem locality_partial_mul {a b : (ι → ℝ) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (i : ι) (φ : ι → ℝ) :
    partialAt (a * b) i φ = a φ * partialAt b i φ + b φ * partialAt a i φ := by
  change fderiv ℝ (a * b) φ (Pi.single i 1) = _
  rw [((ha.differentiable (by simp) φ).hasFDerivAt.mul
    (hb.differentiable (by simp) φ).hasFDerivAt).fderiv]
  rfl

private theorem locality_partial_ofReal {a : (ι → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (i : ι) (φ : ι → ℝ) :
    partialAt (fun x => (a x : ℂ)) i φ = ((partialAt a i φ : ℝ) : ℂ) :=
  congrArg (fun T : (ι → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ
      (ha.differentiable (by simp) φ).hasFDerivAt).fderiv

private theorem locality_partial_conj {a : (ι → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a)
    (i : ι) (φ : ι → ℝ) :
    partialAt (fun x => conj (a x)) i φ = conj (partialAt a i φ) :=
  congrArg (fun T : (ι → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp φ
      (ha.differentiable (by simp) φ).hasFDerivAt).fderiv

private theorem locality_gibbs_ibp {H : (ι → ℝ) → ℝ} {a b : (ι → ℝ) → ℂ}
    (hd : HasGibbsDensity H) (hH : ContDiff ℝ ∞ H)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (i : ι) :
    (∫ φ, partialAt b i φ * a φ ∂gibbsLaw H) =
      -(∫ φ, b φ * (partialAt a i φ - ((partialAt H i φ : ℝ) : ℂ) * a φ) ∂gibbsLaw H) := by
  let d := fun φ => Real.exp (-H φ)
  let v : (ι → ℝ) → ℂ := (fun φ => (d φ : ℂ)) * a
  have hdS : ContDiff ℝ ∞ d := hH.neg.exp
  have hdC : ContDiff ℝ ∞ (fun φ => (d φ : ℂ)) := Complex.ofRealCLM.contDiff.comp hdS
  have hv : ContDiff ℝ ∞ v := hdC.mul ha
  have h1 : Integrable (fun φ => partialAt v i φ * b φ) volume :=
    ((smoothPartial hv i).continuous.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left
  have h2 : Integrable (fun φ => v φ * partialAt b i φ) volume :=
    (hv.continuous.mul (smoothPartial hb i).continuous).integrable_of_hasCompactSupport
      (compactPartial hbc i).mul_left
  have h3 : Integrable (fun φ => v φ * b φ) volume :=
    (hv.continuous.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z _ => hv.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  have hv' (φ : ι → ℝ) :
      partialAt v i φ = (d φ : ℂ) *
        (partialAt a i φ - ((partialAt H i φ : ℝ) : ℂ) * a φ) := by
    change partialAt ((fun φ => (d φ : ℂ)) * a) i φ = _
    rw [locality_partial_mul hdC ha, locality_partial_ofReal hdS]
    have dd : partialAt d i φ = -(d φ * partialAt H i φ) := by
      change fderiv ℝ d φ (Pi.single i 1) = _
      rw [show fderiv ℝ d φ = _ from ((hH.differentiable (by simp) φ).hasFDerivAt.neg.exp).fderiv]
      simp only [smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, partialAt, d]
      ring
    rw [dd]
    push_cast
    ring
  change (∫ φ, v φ * partialAt b i φ) = -(∫ φ, partialAt v i φ * b φ) at he
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  have htilt (f : (ι → ℝ) → ℂ) :
      (∫ φ, f φ ∂gibbsLaw H) =
        (((∫ φ, d φ)⁻¹ : ℝ) : ℂ) * ∫ φ, (d φ : ℂ) * f φ := by
    simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul, Complex.real_smul, integral_const_mul, d]
  rw [htilt, htilt, ← mul_neg]
  congr 1
  simp_rw [hv'] at he
  calc
    (∫ φ, (d φ : ℂ) * (partialAt b i φ * a φ)) = ∫ φ, v φ * partialAt b i φ := by
      apply integral_congr_ae
      filter_upwards with φ
      change (d φ : ℂ) * (partialAt b i φ * a φ) = ((d φ : ℂ) * a φ) * partialAt b i φ
      ring
    _ = _ := he.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun φ => by ring)))

/-- The compact-test Green identity for the generator in the response equation. -/
public theorem locality_compact_green {H : (ι → ℝ) → ℝ} {f b : (ι → ℝ) → ℂ}
    (hd : HasGibbsDensity H) (hH : ContDiff ℝ ∞ H)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    (∫ φ, ∑ i, conj (partialAt b i φ) * partialAt f i φ ∂gibbsLaw H) =
      -(∫ φ, conj (b φ) * localityGenerator H f φ ∂gibbsLaw H) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let C := fun φ => conj (b φ)
  have hC : ContDiff ℝ ∞ C := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hb
  have hCc : HasCompactSupport C := hbc.comp_left (map_zero _)
  have hleft (i : ι) : Integrable (fun φ => partialAt C i φ * partialAt f i φ) μ :=
    ((smoothPartial hC i).continuous.mul (smoothPartial hf i).continuous).integrable_of_hasCompactSupport
      (compactPartial hCc i).mul_right
  have hright (i : ι) : Integrable (fun φ => C φ *
      (partialAt (partialAt f i) i φ - ((partialAt H i φ : ℝ) : ℂ) * partialAt f i φ)) μ :=
    (hC.continuous.mul ((smoothPartial (smoothPartial hf i) i).continuous.sub
      ((Complex.ofRealCLM.contDiff.comp (smoothPartial hH i)).continuous.mul
        (smoothPartial hf i).continuous))).integrable_of_hasCompactSupport hCc.mul_right
  simp_rw [← locality_partial_conj hb, localityGenerator, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    locality_gibbs_ibp hd hH (smoothPartial hf i) hC hCc i

private theorem locality_cutoff_identity (r t : ℝ) (u v : ℂ) :
    ‖(r : ℂ) * v + (t : ℂ) * u‖ ^ 2 =
      (conj ((r : ℂ) ^ 2 * v + ((2 * r * t : ℝ) : ℂ) * u) * v).re +
        t ^ 2 * ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, pow_two]
  ring

/-- Cutoffs in the field give a global gradient bound and the weighted
square integrability for a lower-bounded scalar potential. -/
public theorem locality_scalar_form_domain {H V : (ι → ℝ) → ℝ} {f z : (ι → ℝ) → ℂ}
    (hd : HasGibbsDensity H) (hH : ContDiff ℝ ∞ H) (hV : Continuous V)
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 (gibbsLaw H))
    (hz₂ : MemLp z 2 (gibbsLaw H)) {K : ℝ} (hK : 0 ≤ K) (hVK : ∀ φ, 0 ≤ V φ + K)
    (heq : ∀ φ, -localityGenerator H f φ + (V φ : ℂ) * f φ = z φ) :
    (∀ i, MemLp (partialAt f i) 2 (gibbsLaw H)) ∧
      Integrable (fun φ => (V φ + K) * ‖f φ‖ ^ 2) (gibbsLaw H) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  obtain ⟨B, hB, hB'⟩ := OneForm.cutoffDerivativeBound (X := ι)
  let χ (n : ℕ) (φ : ι → ℝ) := ((OneForm.cutoff n φ : ℝ) : ℂ)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := Complex.ofRealCLM.contDiff.comp (OneForm.cutoffSmooth n)
  have hχc (n : ℕ) : HasCompactSupport (χ n) := (OneForm.cutoffCompact n).comp_left Complex.ofReal_zero
  let u (n : ℕ) := χ n * f
  let b (n : ℕ) := χ n * u n
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := (hχ n).mul hf
  have huc (n : ℕ) : HasCompactSupport (u n) := (hχc n).mul_right
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := (hχ n).mul (hu n)
  have hbc (n : ℕ) : HasCompactSupport (b n) := (hχc n).mul_right
  let E (n : ℕ) (φ : ι → ℝ) : ℝ :=
    (∑ i, ‖partialAt (u n) i φ‖ ^ 2) +
      (OneForm.cutoff n φ) ^ 2 * (V φ + K) * ‖f φ‖ ^ 2
  let M (φ : ι → ℝ) := ‖f φ‖ * ‖z φ‖ + (K + ∑ i, B i ^ 2) * ‖f φ‖ ^ 2
  have hM : Integrable M μ :=
    (hf₂.norm.integrable_mul hz₂.norm).add ((OneForm.integrableNormSq hf₂).const_mul _)
  have hE (n : ℕ) : Continuous (E n) :=
    (continuous_finsetSum _ fun i _ => (smoothPartial (hu n) i).continuous.norm.pow 2).add
      (((OneForm.cutoffSmooth n).continuous.pow 2).mul (hV.add continuous_const) |>.mul
        (hf.continuous.norm.pow 2))
  have hEn (n : ℕ) (φ : ι → ℝ) : 0 ≤ E n φ :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hVK φ)) (sq_nonneg _))
  have hEi (n : ℕ) : Integrable (E n) μ := by
    refine (integrable_finsetSum _ fun i _ => ?_).add ?_
    · have hci := (compactPartial (huc n) i).norm
      exact ((smoothPartial (hu n) i).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (by simpa only [pow_two] using hci.mul_right (f' := fun φ => ‖partialAt (u n) i φ‖))
    · have hc : HasCompactSupport (fun φ : ι → ℝ => OneForm.cutoff n φ ^ 2) := by
        exact (OneForm.cutoffCompact n).comp_left (g := fun a : ℝ => a ^ 2) (by norm_num)
      exact ((((OneForm.cutoffSmooth n).continuous.pow 2).mul (hV.add continuous_const)).mul
        (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport hc.mul_right.mul_right
  have htest (n : ℕ) :
      ∫ φ, E n φ ∂μ ≤ ∫ φ, M φ ∂μ := by
    let P (φ : ι → ℝ) := ∑ i, conj (partialAt (b n) i φ) * partialAt f i φ
    let Q (φ : ι → ℝ) := conj (b n φ) * localityGenerator H f φ
    let S (φ : ι → ℝ) := E n φ - (P φ).re - (Q φ).re
    have hP : Integrable P μ := by
      exact integrable_finsetSum _ fun i _ =>
        ((Complex.continuous_conj.comp (smoothPartial (hb n) i).continuous).mul
          (smoothPartial hf i).continuous).integrable_of_hasCompactSupport
            (((compactPartial (hbc n) i).comp_left (map_zero _)).mul_right)
    have hQ : Integrable Q μ := by
      have hLf : Continuous (localityGenerator H f) :=
        continuous_finsetSum _ fun i _ =>
          (smoothPartial (smoothPartial hf i) i).continuous.sub
            ((Complex.ofRealCLM.contDiff.comp (smoothPartial hH i)).continuous.mul
              (smoothPartial hf i).continuous)
      exact ((Complex.continuous_conj.comp (hb n).continuous).mul hLf).integrable_of_hasCompactSupport
        (((hbc n).comp_left (map_zero _)).mul_right)
    have hg : (∫ φ, P φ ∂μ) = -(∫ φ, Q φ ∂μ) := locality_compact_green hd hH hf (hb n) (hbc n)
    have hgR := congrArg Complex.re hg
    rw [Complex.neg_re] at hgR
    change RCLike.re (∫ φ, P φ ∂μ) = -RCLike.re (∫ φ, Q φ ∂μ) at hgR
    rw [← integral_re hP, ← integral_re hQ] at hgR
    have hS : Integrable S μ := ((hEi n).sub hP.re).sub hQ.re
    have hcast (i : ι) (φ : ι → ℝ) : partialAt (χ n) i φ =
        ((partialAt (OneForm.cutoff n) i φ : ℝ) : ℂ) :=
      locality_partial_ofReal (OneForm.cutoffSmooth n) i φ
    have hidentity (φ : ι → ℝ) :
        S φ = (OneForm.cutoff n φ) ^ 2 *
          ((conj (f φ) * z φ).re + K * ‖f φ‖ ^ 2) +
            (∑ i, (partialAt (OneForm.cutoff n) i φ) ^ 2) * ‖f φ‖ ^ 2 := by
      have hpart (i : ι) :
          ‖partialAt (u n) i φ‖ ^ 2 =
            (conj (partialAt (b n) i φ) * partialAt f i φ).re +
              (partialAt (OneForm.cutoff n) i φ) ^ 2 * ‖f φ‖ ^ 2 := by
        change ‖partialAt (χ n * f) i φ‖ ^ 2 =
          (conj (partialAt (χ n * (χ n * f)) i φ) * partialAt f i φ).re + _
        rw [locality_partial_mul (hχ n) (hu n), locality_partial_mul (hχ n) hf, hcast]
        convert locality_cutoff_identity (OneForm.cutoff n φ)
          (partialAt (OneForm.cutoff n) i φ) (f φ) (partialAt f i φ) using 2
        · simp only [χ]
          ring_nf
        · congr 2
          simp only [u, χ, Pi.mul_apply]
          push_cast
          ring_nf
      have hq : (Q φ).re = (OneForm.cutoff n φ) ^ 2 *
          ((V φ) * ‖f φ‖ ^ 2 - (conj (f φ) * z φ).re) := by
        have hL : localityGenerator H f φ = (V φ : ℂ) * f φ - z φ := by
          linear_combination -(heq φ)
        change (conj (χ n φ * (χ n φ * f φ)) * localityGenerator H f φ).re = _
        rw [hL]
        simp only [χ, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => hpart i)
      change ((∑ i, ‖partialAt (u n) i φ‖ ^ 2) +
        (OneForm.cutoff n φ) ^ 2 * (V φ + K) * ‖f φ‖ ^ 2) - (P φ).re - (Q φ).re = _
      rw [hs, Finset.sum_add_distrib, ← Finset.sum_mul, hq]
      have hpr : (P φ).re = ∑ i, (conj (partialAt (b n) i φ) * partialAt f i φ).re :=
        map_sum Complex.reCLM _ _
      rw [hpr]
      ring
    have hbound (φ : ι → ℝ) : S φ ≤ M φ := by
      rw [hidentity]
      have hpair := Complex.re_le_norm (conj (f φ) * z φ)
      rw [norm_mul, Complex.norm_conj] at hpair
      have hχ₂ : OneForm.cutoff n φ ^ 2 ≤ 1 := by
        obtain ⟨hl, hh⟩ := OneForm.cutoffRange n φ
        nlinarith only [hl, hh]
      have hpart : (∑ i, (partialAt (OneForm.cutoff n) i φ) ^ 2) ≤ ∑ i, B i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hB' n φ i
        rw [← sq_abs (partialAt (OneForm.cutoff n) i φ)]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      calc
        _ ≤ OneForm.cutoff n φ ^ 2 * (‖f φ‖ * ‖z φ‖ + K * ‖f φ‖ ^ 2) +
            (∑ i, B i ^ 2) * ‖f φ‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hpair _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hpart (sq_nonneg _))
        _ ≤ 1 * (‖f φ‖ * ‖z φ‖ + K * ‖f φ‖ ^ 2) + (∑ i, B i ^ 2) * ‖f φ‖ ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_right hχ₂
            (show 0 ≤ ‖f φ‖ * ‖z φ‖ + K * ‖f φ‖ ^ 2 by positivity)) _
        _ = M φ := by dsimp [M]; ring
    have hm := integral_mono hS hM hbound
    change (∫ φ, E n φ - (P φ).re - (Q φ).re ∂μ) ≤ _ at hm
    have hp : Integrable (fun φ => (P φ).re) μ := hP.re
    have hq : Integrable (fun φ => (Q φ).re) μ := hQ.re
    have hfp : Integrable (fun φ => E n φ - (P φ).re) μ := (hEi n).sub hp
    rw [integral_sub hfp hq, integral_sub (hEi n) hp] at hm
    change (∫ φ, (P φ).re ∂μ) = -(∫ φ, (Q φ).re ∂μ) at hgR
    linarith only [hm, hgR]
  let J (φ : ι → ℝ) :=
    (∑ i, ‖partialAt f i φ‖ ^ 2) + (V φ + K) * ‖f φ‖ ^ 2
  have hlim (φ : ι → ℝ) : ∀ᶠ n in atTop, E n φ = J φ := by
    filter_upwards [OneForm.cutoffEventuallyOne φ,
      eventually_all.mpr fun i => OneForm.cutoffDerivativeEventuallyZero φ i] with n hn hnd
    have h1 := hn φ (Metric.mem_ball_self zero_lt_one)
    have hpart (i : ι) : partialAt (u n) i φ = partialAt f i φ := by
      change partialAt (χ n * f) i φ = _
      rw [locality_partial_mul (hχ n) hf, locality_partial_ofReal (OneForm.cutoffSmooth n)]
      simp only [χ, h1, hnd i, Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_zero, add_zero]
    simp only [E, J, hpart, h1, one_pow, one_mul]
  have hJ : Continuous J := (continuous_finsetSum _ fun i _ =>
    (smoothPartial hf i).continuous.norm.pow 2).add ((hV.add continuous_const).mul (hf.continuous.norm.pow 2))
  have hJn (φ : ι → ℝ) : 0 ≤ J φ :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (hVK φ) (sq_nonneg _))
  have hfinite : Integrable J μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hJ.aestronglyMeasurable (ae_of_all _ hJn)).mp
    have hfat := lintegral_liminf_le (μ := μ) (u := atTop)
      (f := fun n φ => ENNReal.ofReal (E n φ)) fun n => (hE n).measurable.ennreal_ofReal
    have hl (φ : ι → ℝ) :
        liminf (fun n => ENNReal.ofReal (E n φ)) atTop = ENNReal.ofReal (J φ) :=
      (tendsto_const_nhds.congr' ((hlim φ).mono fun _ he => (congrArg ENNReal.ofReal he).symm)).liminf_eq
    simp_rw [hl] at hfat
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ φ, M φ ∂μ)) (hfat.trans ?_)
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hEi n) (ae_of_all _ (hEn n))]
    exact ENNReal.ofReal_le_ofReal (htest n)
  refine ⟨fun i => (memLp_two_iff_integrable_sq_norm
    (smoothPartial hf i).continuous.aestronglyMeasurable).mpr (hfinite.mono' ?_ ?_), ?_⟩
  · exact (smoothPartial hf i).continuous.norm.pow 2 |>.aestronglyMeasurable
  · exact ae_of_all _ fun φ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (‖partialAt f j φ‖)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (hVK φ) (sq_nonneg _)))
  · apply hfinite.mono' ((hV.add continuous_const).mul (hf.continuous.norm.pow 2)).aestronglyMeasurable
    exact ae_of_all _ fun φ => by
      change ‖(V φ + K) * ‖f φ‖ ^ 2‖ ≤ J φ
      rw [Real.norm_of_nonneg (mul_nonneg (hVK φ) (sq_nonneg _))]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Phi44.Proofs
