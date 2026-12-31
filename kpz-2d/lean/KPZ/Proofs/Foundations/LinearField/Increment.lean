module

public import KPZ.Proofs.Foundations.LinearField.Conjugacy
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Common.Noise

/-! The split into past noise and the noise on the increment interval. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem pastExp_split {r t s a : ℝ} (hrt : r < t) :
    Real.exp (-a * (t - r)) * pastExp a r s =
      pastExp a t s - (Icc r t).indicator (pastExp a t) s := by
  by_cases hs : s < r
  · have ht := hs.trans hrt
    have hn : s ∉ Icc r t := fun h => (not_le_of_gt hs) h.1
    rw [pastExp, ite_eq_left hs, pastExp, ite_eq_left ht, indicator_of_notMem hn, sub_zero, ← Real.exp_add]
    congr 1
    ring
  · rw [pastExp, ite_eq_right hs, mul_zero]
    by_cases ht : s < t
    · rw [indicator_of_mem (show s ∈ Icc r t from ⟨le_of_not_gt hs, ht.le⟩), sub_self]
    · have hzero : pastExp a t s = 0 := ite_eq_right ht
      rw [hzero]
      by_cases h : s ∈ Icc r t
      · rw [indicator_of_mem h, hzero, sub_zero]
      · rw [indicator_of_notMem h, sub_zero]

private theorem modeProfile_split (η : Mollifier) (d : ℝ) (m : Fin 2 → ℤ)
    {r t : ℝ} (hrt : r < t) (p : ℝ × Plane) :
    (Real.exp (-N * ‖angularFrequency l m‖ ^ 2 / 2 * (t - r)) : ℂ) *
        modeProfile η d l N m r p =
      modeProfile η d l N m t p -
        (Icc r t ×ˢ (univ : Set Plane)).indicator (modeProfile η d l N m t) p := by
  classical
  by_cases hm : m = 0
  · by_cases hp : p ∈ Icc r t ×ˢ (univ : Set Plane) <;> simp [modeProfile, hm, hp]
  · have he := pastExp_split (a := N * ‖angularFrequency l m‖ ^ 2 / 2) (s := p.1) hrt
    have harg : -N * ‖angularFrequency l m‖ ^ 2 / 2 * (t - r) =
        -(N * ‖angularFrequency l m‖ ^ 2 / 2) * (t - r) := by ring
    simp only [modeProfile, hm, ↓reduceIte, harg]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, he, Complex.ofReal_sub]
    by_cases hp : p.1 ∈ Icc r t
    · rw [indicator_of_mem (show p ∈ Icc r t ×ˢ (univ : Set Plane) from ⟨hp, mem_univ _⟩), indicator_of_mem hp]
      simp only [modeProfile, hm, ↓reduceIte, sub_self, zero_mul]
    · have hn : p ∉ Icc r t ×ˢ (univ : Set Plane) := fun h => hp h.1
      rw [indicator_of_notMem hn, indicator_of_notMem hp, Complex.ofReal_zero, sub_zero, sub_zero]

private theorem hasSum_noise_from_lp (hξ : IsWhiteNoise l ξ P)
    {B : (Fin 2 → ℤ) → NoiseSpace l} {H : NoiseSpace l}
    (hB : Summable (fun m => ‖B m‖))
    (hH : ∀ᵐ p ∂spaceTimeMeasure l, HasSum (fun m => B m p) (H p)) :
    ∀ᵐ ω ∂P, HasSum (fun m => Noise.whiteNoiseToL2 hξ (B m) ω) (ξ H ω) := by
  have hen : (∑' m, ‖B m‖ₑ) ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hB
  have hsum : (∑' m, B m) = H := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hen, hH] with p hp hph
    exact hp.unique hph
  let W := (Noise.whiteNoiseToL2 hξ).toContinuousLinearMap
  have hW : (∑' m, ‖W (B m)‖ₑ) ≠ ⊤ := by
    simpa only [W, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.enorm_map] using hen
  have he : (∑' m, W (B m)) = W H := by rw [← hsum, W.map_tsum hB.of_norm]
  filter_upwards [Lp.hasSum_coeFn_tsum hW, Noise.whiteNoiseToL2_ae_eval hξ H] with ω hω hξω
  rw [he, show W H ω = ξ H ω from hξω] at hω
  exact hω

public theorem height_increment_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) {r t : ℝ} (hrt : r < t) (x : Plane) :
    let H := (profile_memLp η hd hd₁ hl hlt hN t x).toLp _
    (fun ω => stationaryHeatHeight η d N ξ t ω x -
      heatFlow (N * (t-r)) (stationaryHeatHeight η d N ξ r ω) x) =ᵐ[P]
        ξ (restrictTest (Icc r t ×ˢ univ) H) := by
  dsimp only
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let H := (profile_memLp η hd hd₁ hl hlt hN t x).toLp _
  let S := Icc r t ×ˢ (univ : Set Plane)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  let R := restrictTest S H
  let k := angularFrequency l
  let D (m : Fin 2 → ℤ) := Real.exp (-N * ‖k m‖ ^ 2 / 2 * (t - r))
  let A (m : Fin 2 → ℤ) := (D m : ℂ) * character (k m) x
  let B (m : Fin 2 → ℤ) (b : Bool) := modeTest η d hl₀ hlt hN m r b
  let T (m : Fin 2 → ℤ) : NoiseSpace l := (A m).re • B m true - (A m).im • B m false
  have hD (m : Fin 2 → ℤ) : ‖A m‖ ≤ 1 := by
    dsimp only [A]
    rw [norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN.le)
        (sq_nonneg _)) (by norm_num)) (sub_nonneg.mpr hrt.le))
  have hT (m : Fin 2 → ℤ) : ‖T m‖ ≤ 2 * gain l N * |cutoffCoefficient η d l m| := by
    have hr := (Complex.abs_re_le_norm (A m)).trans (hD m)
    have hi := (Complex.abs_im_le_norm (A m)).trans (hD m)
    have hb (b : Bool) := norm_modeTest_le η d hl₀ hlt hN m r b
    change ‖(A m).re • B m true - (A m).im • B m false‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hr (hb true) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul hi (hb false) (norm_nonneg _) zero_le_one
    linarith only [h1, h2]
  have hsum : Summable (fun m => ‖T m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hT (Summable.mul_left _ ?_)
    simpa only [one_mul, pow_zero] using summable_cutoff η hd hl₀ hlt 0
  have hTc (m : Fin 2 → ℤ) : ⇑(T m) =ᵐ[spaceTimeMeasure l] fun p =>
      (modeProfile η d l N m r p * A m).re := by
    filter_upwards [Lp.coeFn_sub ((A m).re • B m true) ((A m).im • B m false),
      Lp.coeFn_smul (A m).re (B m true), Lp.coeFn_smul (A m).im (B m false),
      modeTest_ae η d hl₀ hlt hN m r true, modeTest_ae η d hl₀ hlt hN m r false]
      with p hp hr hi htrue hfalse
    simp only [T, hp, Pi.sub_apply, hr, hi, Pi.smul_apply, smul_eq_mul, B,
      htrue, hfalse, ↓reduceIte, Bool.false_eq_true, Complex.mul_re]
    ring
  have hprofile : ∀ᵐ p ∂spaceTimeMeasure l, HasSum (fun m => T m p) ((H - R) p) := by
    filter_upwards [ae_all_iff.2 hTc, Lp.coeFn_sub H R, KPZ.restrictTest_ae hS H,
      (profile_memLp η hd hd₁ hl hlt hN t x).coeFn_toLp] with p hpc hp hR hH
    change H p = _ at hH
    have h := profile_hasSum η hd hd₁ hl hlt hN t x p
    have h' := (Complex.reCLM.hasSum h)
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h'
    rw [hp, Pi.sub_apply, hR, hH]
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS, hH, sub_self]
      refine hasSum_zero.congr_fun fun m => ?_
      rw [hpc]
      dsimp only [A, D]
      rw [← mul_assoc, mul_comm (modeProfile η d l N m r p), modeProfile_split η d m hrt,
        indicator_of_mem hpS, sub_self, zero_mul, Complex.zero_re]
    · rw [indicator_of_notMem hpS, sub_zero]
      refine h'.congr_fun fun m => ?_
      rw [hpc]
      dsimp only [A, D]
      rw [← mul_assoc, mul_comm (modeProfile η d l N m r p), modeProfile_split η d m hrt,
        indicator_of_notMem hpS, sub_zero]
  let W := Noise.whiteNoiseToL2 hξ
  have hWT (m : Fin 2 → ℤ) : ⇑(W (T m)) =ᵐ[P] fun ω =>
      (modeNoise η d hl₀ hlt hN ξ m r ω * A m).re := by
    rw [show W (T m) = (A m).re • W (B m true) - (A m).im • W (B m false) by
      simp only [T, map_sub, map_smul]]
    filter_upwards [Lp.coeFn_sub ((A m).re • W (B m true)) ((A m).im • W (B m false)),
      Lp.coeFn_smul (A m).re (W (B m true)), Lp.coeFn_smul (A m).im (W (B m false)),
      Noise.whiteNoiseToL2_ae_eval hξ (B m true), Noise.whiteNoiseToL2_ae_eval hξ (B m false)]
      with ω hω hr hi htrue hfalse
    rw [hω]
    simp only [Pi.sub_apply, hr, hi, Pi.smul_apply, smul_eq_mul, W, htrue, hfalse]
    change _ = (Complex.mk (ξ (B m true) ω) (ξ (B m false) ω) * A m).re
    exact (by
      have h (u v : ℝ) (z : ℂ) :
          z.re * u - z.im * v = (Complex.mk u v * z).re := by
        rw [Complex.mul_re]
        change z.re * u - z.im * v = u * z.re - v * z.im
        ring
      exact h (ξ (B m true) ω) (ξ (B m false) ω) (A m))
  filter_upwards [height_eval_ae hξ η hd hd₁ hl hlt hN t x,
    complex_height_series_ae hξ η hd hd₁ hl hlt hN r, hasSum_noise_from_lp hξ hsum hprofile,
    ae_all_iff.2 hWT, IsWhiteNoise.ae_eval_sub hξ H R] with ω hω hseries hnoise hterm hsub
  have hc : Summable (fun m => ‖modeNoise η d hl₀ hlt hN ξ m r ω‖) := by
    simpa only [pow_zero, one_mul] using hseries.1 0
  have hh := heat_flow_hasSum (mul_pos hN (sub_pos.mpr hrt))
    (stationaryHeatHeight η d N ξ r ω).continuous k
    (fun m => modeNoise η d hl₀ hlt hN ξ m r ω) hc hseries.2 x
  have hh' := Complex.reCLM.hasSum hh
  have hn := hnoise.congr_fun (fun m => (hterm m).symm)
  have he (m : Fin 2 → ℤ) :
      (modeNoise η d hl₀ hlt hN ξ m r ω * A m).re =
        (Complex.reCLM (↑(Real.exp (-(N * (t - r)) * ‖k m‖ ^ 2 / 2)) *
          modeNoise η d hl₀ hlt hN ξ m r ω * character (k m) x)) := by
    dsimp only [A, D]
    rw [show -N * ‖k m‖ ^ 2 / 2 * (t - r) =
      -(N * (t - r)) * ‖k m‖ ^ 2 / 2 by ring]
    simp only [Complex.reCLM_apply]
    congr 1
    ring
  have hheat := (hh'.congr_fun he).unique hn
  change heatFlow (N * (t-r)) (stationaryHeatHeight η d N ξ r ω) x = ξ (H - R) ω at hheat
  rw [hω, hheat, ← hsub]
  exact sub_sub_cancel _ _

end KPZ.Foundations.LinearField
