module

public import SigmaModel.Defs.Loc.Chords
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scalar estimates for `LocFreeMoment` (L3083–L3089). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

theorem absorbMomentTerms (k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let R := 4 * (1 + Real.sqrt a) * Real.sqrt (k + 2 : ℝ)
    a * (k + 1) * t ^ k + t ^ (k + 1) ≤ (t ^ (k + 2) + R ^ (k + 2)) / 2 := by
  dsimp only
  let R := 4 * (1 + Real.sqrt a) * Real.sqrt (k + 2 : ℝ)
  have hs : 1 ≤ Real.sqrt (k + 2 : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR : 4 ≤ R := by
    dsimp [R]
    nlinarith [Real.sqrt_nonneg a,
      mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hs)]
  have hR₂ : 4 * (a * (k + 1)) ≤ R ^ 2 := by
    dsimp [R]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 2)]
    have hb : a ≤ (1 + Real.sqrt a) ^ 2 := by
      nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]
    have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ (k : ℝ) + 2 by positivity)
    nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) k)]
  change _ ≤ (t ^ (k + 2) + R ^ (k + 2)) / 2
  have hpoly (u : ℝ) (hu : R ≤ u) :
      a * (k + 1) * u ^ k + u ^ (k + 1) ≤ u ^ (k + 2) / 2 := by
    have hu' : 0 ≤ u := by linarith
    have hu₂ := pow_le_pow_left₀ (by linarith : 0 ≤ R) hu 2
    rw [pow_succ u k, pow_add u k 2]
    have hh : a * (k + 1) + u ≤ u ^ 2 / 2 := by
      nlinarith [mul_nonneg hu' (show 0 ≤ u - 4 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hu' k)]
  rcases le_total R t with h | h
  · linarith [hpoly t h, pow_nonneg (show 0 ≤ R by linarith) (k + 2)]
  · have h₁ := pow_le_pow_left₀ ht h k
    have h₂ := pow_le_pow_left₀ ht h (k + 1)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a * (k + 1) by positivity)
    linarith [hpoly R le_rfl, pow_nonneg ht (k + 2)]

private theorem ofReal_badIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} (hW : MemLp W 2 μ) (hW₀ : ∀ᵐ q ∂μ, 0 ≤ W q)
    {bad : Set Ω} (hb : MeasurableSet bad) :
    ENNReal.ofReal (∫ q in bad, W q ∂μ) ≤ eLpNorm W 2 μ * μ bad ^ (1 / 2 : ℝ) := by
  let f := fun q => ENNReal.ofReal (W q)
  let g : Ω → ℝ≥0∞ := bad.indicator fun _ => 1
  have hf : AEMeasurable f μ := hW.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg : Measurable g := measurable_const.indicator hb
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg.aemeasurable
  have hl : (∫⁻ q, (f * g) q ∂μ) = ENNReal.ofReal (∫ q in bad, W q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hW.integrable (by norm_num)).integrableOn
      (ae_restrict_of_ae hW₀), ← lintegral_indicator hb]
    congr 1
    funext q
    by_cases hq : q ∈ bad <;> simp [f, g, hq]
  have hfr : (∫⁻ q, f q ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm W 2 μ := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hW.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_enorm]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hW₀] with q hq
    rw [← ofReal_norm, Real.norm_of_nonneg hq]
  have hgr : (∫⁻ q, g q ^ (2 : ℝ) ∂μ) = μ bad := by
    have he : (fun q => g q ^ (2 : ℝ)) = bad.indicator (fun _ => 1) := by
      funext q
      by_cases hq : q ∈ bad <;> simp [g, hq]
    rw [he, lintegral_indicator hb]
    simp
  rwa [hl, hfr, hgr] at h

theorem momentOfIntegralBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W Z : Ω → ℝ} (hW : MemLp W 2 μ) (hW₀ : ∀ᵐ q ∂μ, 0 ≤ W q)
    {p : ℕ} (hp : 2 ≤ p) (hz : Integrable (fun q => W q * |Z q| ^ p) μ)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) {bad : Set Ω} (hb : MeasurableSet bad)
    (h : (∫ q, W q * |Z q| ^ p ∂μ) ≤ R ^ p * (∫ q, W q ∂μ) +
      E * (∫ q in bad, W q ∂μ)) :
    locMoment μ p W Z ≤ ENNReal.ofReal R * locMoment μ p W (fun _ => 1) +
      (ENNReal.ofReal E * μ bad ^ (1 / 2 : ℝ)) ^ (p : ℝ)⁻¹ *
        eLpNorm W 2 μ ^ (p : ℝ)⁻¹ := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hinv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp'.le
  have hinv' : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
  have hiW := hW.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiZ : ENNReal.ofReal (∫ q, W q * |Z q| ^ p ∂μ) =
      ∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Z q| ^ (p : ℝ) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hz]
    · apply lintegral_congr_ae
      filter_upwards [hW₀] with q hq
      rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_natCast]
    · filter_upwards [hW₀] with q hq
      positivity
  have hnon : 0 ≤ ∫ q in bad, W q ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae hW₀)
  have hr := ENNReal.ofReal_le_ofReal h
  rw [hiZ, ENNReal.ofReal_add (mul_nonneg (pow_nonneg hR _) (integral_nonneg_of_ae hW₀))
      (mul_nonneg hE hnon), ENNReal.ofReal_mul (pow_nonneg hR _), ENNReal.ofReal_pow hR,
      ENNReal.ofReal_mul hE, ofReal_integral_eq_lintegral_ofReal hiW hW₀] at hr
  have hr' := hr.trans (add_le_add le_rfl
    (mul_le_mul' le_rfl (ofReal_badIntegral hW hW₀ hb)))
  unfold locMoment
  simp only [abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
  refine (ENNReal.rpow_le_rpow hr' hinv).trans ?_
  refine (ENNReal.rpow_add_le_add_rpow _ _ hinv hinv').trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_natCast,
    ENNReal.rpow_rpow_inv hp'.ne']
  have he : ENNReal.ofReal E * (eLpNorm W 2 μ * μ bad ^ (1 / 2 : ℝ)) =
      (ENNReal.ofReal E * μ bad ^ (1 / 2 : ℝ)) * eLpNorm W 2 μ := by ac_rfl
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hinv]

private theorem integrable_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W f : Ω → ℝ} (hW : Integrable W μ) (hf : Measurable f) (B : ℝ)
    (hB : ∀ q, |f q| ≤ B) : Integrable (fun q => W q * f q) μ :=
  hW.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
    simpa only [Real.norm_eq_abs] using hB q)

theorem momentOfScoreIdentity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W Z S T : Ω → ℝ}
    (hW : MemLp W 2 μ) (hW₀ : ∀ᵐ q ∂μ, 0 ≤ W q)
    (hZ : Measurable Z) (hS : Measurable S) (hT : Measurable T)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 1 ≤ M)
    (hz : ∀ q, |Z q| ≤ M) (hs : ∀ q, |S q| ≤ M) (ht : ∀ q, |T q| ≤ a)
    {good : Set Ω} (hg : MeasurableSet good) (hgood : ∀ q ∈ good, |Z q - S q| ≤ 1)
    (k : ℕ) (hp : Even (k + 2))
    (hibp : (∫ q, W q * (Z q ^ (k + 1) * S q) ∂μ) =
      ∫ q, W q * ((k + 1) * Z q ^ k * T q) ∂μ) :
    let p := k + 2
    locMoment μ p W Z ≤
      ENNReal.ofReal (4 * (1 + Real.sqrt a) * Real.sqrt p) *
        locMoment μ p W (fun _ => 1) +
      (ENNReal.ofReal (4 * M ^ p) * μ goodᶜ ^ (1 / 2 : ℝ)) ^ (p : ℝ)⁻¹ *
        eLpNorm W 2 μ ^ (p : ℝ)⁻¹ := by
  dsimp only
  let R := 4 * (1 + Real.sqrt a) * Real.sqrt (k + 2 : ℝ)
  let err : Ω → ℝ := goodᶜ.indicator fun _ => 2 * M ^ (k + 2)
  have hM₀ : 0 ≤ M := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpw (q : Ω) (r : ℕ) : |Z q| ^ r ≤ M ^ r :=
    pow_le_pow_left₀ (abs_nonneg _) (hz q) _
  have hpoint (q : Ω) :
      |Z q| ^ (k + 2) ≤ Z q ^ (k + 1) * S q + |Z q| ^ (k + 1) + err q := by
    have he : |Z q| ^ (k + 2) - Z q ^ (k + 1) * S q =
        Z q ^ (k + 1) * (Z q - S q) := by rw [hp.pow_abs, pow_succ]; ring
    by_cases hq : q ∈ good
    · rw [show err q = 0 by simp [err, hq], add_zero]
      have h : Z q ^ (k + 1) * (Z q - S q) ≤ |Z q| ^ (k + 1) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (by positivity) (hgood q hq))
      linarith
    · have hF : -(Z q ^ (k + 1) * S q) ≤ M ^ (k + 2) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_pow, pow_succ M]
        exact mul_le_mul (hpw q _) (hs q) (abs_nonneg _) (pow_nonneg hM₀ _)
      rw [show err q = 2 * M ^ (k + 2) by simp [err, hq]]
      linarith [hpw q (k + 2), pow_nonneg (abs_nonneg (Z q)) (k + 1)]
  have hwt (q : Ω) : (k + 1 : ℝ) * Z q ^ k * T q ≤ a * (k + 1) * |Z q| ^ k := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    calc
      _ ≤ ((k : ℝ) + 1) * |Z q| ^ k * a :=
        mul_le_mul_of_nonneg_left (ht q) (by positivity)
      _ = _ := by ring
  have hw := hW.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiZ : Integrable (fun q => W q * |Z q| ^ (k + 2)) μ :=
    integrable_weighted hw ((continuous_abs.measurable.comp hZ).pow_const _) _ fun q => by
      rw [abs_of_nonneg (by positivity)]; exact hpw q _
  have hiS : Integrable (fun q => W q * (Z q ^ (k + 1) * S q)) μ :=
    integrable_weighted hw ((hZ.pow_const _).mul hS) (M ^ (k + 2)) fun q => by
      rw [abs_mul, abs_pow, pow_succ M]
      exact mul_le_mul (hpw q _) (hs q) (abs_nonneg _) (pow_nonneg hM₀ _)
  have hiT : Integrable (fun q => W q * ((k + 1) * Z q ^ k * T q)) μ :=
    integrable_weighted hw ((measurable_const.mul (hZ.pow_const _)).mul hT)
      ((k + 1) * M ^ k * a) fun q => by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpw q k) (by positivity))
        (ht q) (abs_nonneg _) (by positivity)
  have hiE : Integrable (fun q => W q * err q) μ :=
    integrable_weighted hw (measurable_const.indicator hg.compl) (2 * M ^ (k + 2)) fun q => by
      by_cases hq : q ∈ good <;> simp [err, hq, abs_of_nonneg hM₀, hM₀]
  have hscale : (∫ q, W q * err q ∂μ) = (2 * M ^ (k + 2)) * (∫ q in goodᶜ, W q ∂μ) := by
    have he : (fun q => W q * err q) =
        goodᶜ.indicator (fun q => (2 * M ^ (k + 2)) * W q) := by
      funext q
      by_cases hq : q ∈ good <;> simp [err, hq, mul_comm]
    rw [he, integral_indicator hg.compl, integral_const_mul]
  have hJ := integral_mono_ae hiZ
    (((hiS.sub hiT).add
      ((hiZ.add (hw.mul_const (R ^ (k + 2)))).div_const 2)).add hiE) (by
        filter_upwards [hW₀] with q hq
        have h := absorbMomentTerms k ha (abs_nonneg (Z q))
        dsimp only at h
        have ht' := hwt q
        have hz' := hpoint q
        have hs' : |Z q| ^ (k + 2) ≤
            Z q ^ (k + 1) * S q - (k + 1) * Z q ^ k * T q +
            (|Z q| ^ (k + 2) + R ^ (k + 2)) / 2 + err q := by
          change _ ≤ (|Z q| ^ (k + 2) + R ^ (k + 2)) / 2 at h
          linarith
        have hh := mul_le_mul_of_nonneg_left hs' hq
        simp only [mul_div_assoc', mul_add, mul_sub] at hh
        exact hh)
  have hJ' : (∫ q, W q * |Z q| ^ (k + 2) ∂μ) ≤
      R ^ (k + 2) * (∫ q, W q ∂μ) + (4 * M ^ (k + 2)) * (∫ q in goodᶜ, W q ∂μ) := by
    let f : Ω → ℝ := fun q => W q * (Z q ^ (k + 1) * S q)
    let g : Ω → ℝ := fun q => W q * ((k + 1) * Z q ^ k * T q)
    let u : Ω → ℝ := fun q => W q * |Z q| ^ (k + 2)
    let v : Ω → ℝ := fun q => W q * R ^ (k + 2)
    let w : Ω → ℝ := fun q => W q * err q
    let m : Ω → ℝ := fun q => (u q + v q) / 2
    have hm : Integrable m μ := (hiZ.add (hw.mul_const (R ^ (k + 2)))).div_const 2
    change (∫ q, u q ∂μ) ≤ ∫ q, (f q - g q + m q) + w q ∂μ at hJ
    have hs : (∫ q, f q - g q ∂μ) = (∫ q, f q ∂μ) - (∫ q, g q ∂μ) :=
      integral_sub hiS hiT
    have hfm : (∫ q, f q - g q + m q ∂μ) = (∫ q, f q - g q ∂μ) + (∫ q, m q ∂μ) :=
      integral_add (hiS.sub hiT) hm
    have hfw : (∫ q, f q - g q + m q + w q ∂μ) =
        (∫ q, f q - g q + m q ∂μ) + (∫ q, w q ∂μ) :=
      integral_add ((hiS.sub hiT).add hm) hiE
    rw [hfw, hfm, hs] at hJ
    dsimp only [f, g, w] at hJ
    rw [hibp, sub_self, zero_add, hscale] at hJ
    have hmi : (∫ q, m q ∂μ) =
        ((∫ q, u q ∂μ) + (∫ q, W q ∂μ) * R ^ (k + 2)) / 2 := by
      dsimp only [m, u, v]
      rw [integral_div, integral_add hiZ (hw.mul_const (R ^ (k + 2))), integral_mul_const]
    rw [hmi] at hJ
    dsimp only [u] at hJ
    linarith
  simpa only [Nat.cast_add, Nat.cast_ofNat, R] using
    momentOfIntegralBound hW hW₀ (p := k + 2) (by omega) hiZ hR
      (show 0 ≤ 4 * M ^ (k + 2) by positivity) hg.compl hJ'

end SigmaModel.LocFreeMoment
