module

public import KPZ.Proofs.Foundations.LinearField.Conjugacy
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Noise

/-! Bilinear covariance of the real isonormal process applied to complex mode tests. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem integral_of_components {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (b c : Bool) :
    Integrable (fun x => (if b then (f x).re else (f x).im) *
      (if c then (g x).re else (g x).im)) μ := by
  have H (F : A → ℂ) (hF : MemLp F 2 μ) (a : Bool) :
      MemLp (fun x => if a then (F x).re else (F x).im) 2 μ := by
    cases a
    · exact hF.of_le (Complex.continuous_im.comp_aestronglyMeasurable hF.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => Complex.abs_im_le_norm (F x))
    · exact hF.of_le (Complex.continuous_re.comp_aestronglyMeasurable hF.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => Complex.abs_re_le_norm (F x))
  exact (H f hf b).integrable_mul (H g hg c)

private theorem integral_complex_mul_re {X : Type*} [MeasurableSpace X] {m : Measure X} {u v : X → ℂ}
    (hu : MemLp u 2 m) (hv : MemLp v 2 m) :
    (∫ x, u x * v x ∂m).re = (∫ x, (u x).re * (v x).re ∂m) -
      ∫ x, (u x).im * (v x).im ∂m := by
  change Complex.reCLM (∫ x, u x * v x ∂m) = _
  rw [← Complex.reCLM.integral_comp_comm (show Integrable (fun x => u x * v x) m from hu.integrable_mul hv)]
  simp only [Complex.reCLM_apply, Complex.mul_re]
  exact integral_sub (integral_of_components hu hv true true)
    (integral_of_components hu hv false false)
private theorem integral_complex_mul_im {X : Type*} [MeasurableSpace X] {m : Measure X} {u v : X → ℂ}
    (hu : MemLp u 2 m) (hv : MemLp v 2 m) :
    (∫ x, u x * v x ∂m).im = (∫ x, (u x).re * (v x).im ∂m) +
      ∫ x, (u x).im * (v x).re ∂m := by
  change Complex.imCLM (∫ x, u x * v x ∂m) = _
  rw [← Complex.imCLM.integral_comp_comm (show Integrable (fun x => u x * v x) m from hu.integrable_mul hv)]
  simp only [Complex.imCLM_apply, Complex.mul_im]
  exact integral_add (integral_of_components hu hv true false)
    (integral_of_components hu hv false true)

private theorem eq_integral_mul_of_components {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f g : A → ℂ} {F G : B → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hF : MemLp F 2 ν) (hG : MemLp G 2 ν)
    (h : ∀ b c : Bool,
      (∫ x, (if b then (f x).re else (f x).im) * (if c then (g x).re else (g x).im) ∂μ) =
      ∫ x, (if b then (F x).re else (F x).im) * (if c then (G x).re else (G x).im) ∂ν) :
    (∫ x, f x * g x ∂μ) = ∫ x, F x * G x ∂ν := by
  apply Complex.ext
  · rw [integral_complex_mul_re hf hg, integral_complex_mul_re hF hG]
    exact congrArg₂ (· - ·) (h true true) (h false false)
  · rw [integral_complex_mul_im hf hg, integral_complex_mul_im hF hG]
    exact congrArg₂ (· + ·) (h true false) (h false true)

public theorem modeNoise_product_integral [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N)
    (m n : Fin 2 → ℤ) (t r : ℝ) :
    (∫ ω, modeNoise η d hl hlt hN ξ m t ω * modeNoise η d hl hlt hN ξ n r ω ∂P) =
      ∫ p, modeProfile η d l N m t p * modeProfile η d l N n r p ∂spaceTimeMeasure l := by
  let Z (m : Fin 2 → ℤ) (t : ℝ) := modeNoise η d hl hlt hN ξ m t
  let F (m : Fin 2 → ℤ) (t : ℝ) := modeProfile η d l N m t
  change (∫ ω, Z m t ω * Z n r ω ∂P) = _
  apply eq_integral_mul_of_components
    (memLp_modeNoise hξ η d hl hlt hN (by norm_num) (by norm_num) m t)
    (memLp_modeNoise hξ η d hl hlt hN (by norm_num) (by norm_num) n r)
    (modeProfile_memLp η d hl hlt hN m t) (modeProfile_memLp η d hl hlt hN n r)
  intro b c
  let u := modeTest η d hl hlt hN m t b
  let v := modeTest η d hl hlt hN n r c
  have he (m : Fin 2 → ℤ) (t : ℝ) (b : Bool) (ω : Ω) :
      (if b then (Z m t ω).re else (Z m t ω).im) = ξ (modeTest η d hl hlt hN m t b) ω := by
    cases b <;> rfl
  change (∫ ω, (if b then (Z m t ω).re else (Z m t ω).im) *
    (if c then (Z n r ω).re else (Z n r ω).im) ∂P) = _
  simp_rw [he]
  rw [hξ.integral_mul, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modeTest_ae η d hl hlt hN m t b, modeTest_ae η d hl hlt hN n r c] with p hp hq
  rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm, hp, hq]

private theorem integral_pastExp_product {a : ℝ} (ha : 0 < a) (t r : ℝ) :
    (∫ s, pastExp a t s * pastExp a r s) =
      Real.exp (-a * |t-r|) / (2 * a) := by
  have step (t r : ℝ) (hrt : r ≤ t) :
      (∫ s, pastExp a t s * pastExp a r s) = Real.exp (-a * (t-r)) / (2 * a) := by
    have he (s : ℝ) : pastExp a t s * pastExp a r s =
        (Iio r).indicator (fun u => Real.exp (-a * (t+r)) * Real.exp ((2*a)*u)) s := by
      by_cases h : s < r
      · have ht := h.trans_le hrt
        simp only [pastExp, h, ht, ↓reduceIte, indicator_of_mem (mem_Iio.mpr h), ← Real.exp_add]
        congr 1
        ring
      · simp [pastExp, h]
    simp_rw [he]
    rw [integral_indicator measurableSet_Iio, integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic,
      integral_exp_mul_Iic (by positivity : 0 < 2 * a), ← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  rcases le_total r t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), step t r h]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    simp_rw [mul_comm (pastExp a t _)]
    exact step r t h

public theorem modeProfile_covariance (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤)
    (hN : 0 < N) (m n : Fin 2 → ℤ) (t r : ℝ) :
    (∫ p, modeProfile η d l N m t p * modeProfile η d l N n r p ∂spaceTimeMeasure l) =
      if m ≠ 0 ∧ n = -m then
        ((cosineTransform η (d • angularFrequency l m) ^ 2 /
          (N * l.toReal ^ 2 * ‖angularFrequency l m‖ ^ 2) *
          Real.exp (-N * ‖angularFrequency l m‖ ^ 2 * |t-r| / 2) : ℝ) : ℂ)
      else 0 := by
  classical
  by_cases hm : m = 0
  · simp [modeProfile, hm]
  by_cases hn : n = 0
  · simp [modeProfile, hm, hn]
  let k := angularFrequency l
  let a (m : Fin 2 → ℤ) := N * ‖k m‖ ^ 2 / 2
  let c := cutoffCoefficient η d l
  have he (p : ℝ × Plane) : modeProfile η d l N m t p * modeProfile η d l N n r p =
      (c m * c n : ℝ) * ((pastExp (a m) t p.1 * pastExp (a n) r p.1 : ℝ) : ℂ) *
        character (k (-(m+n))) p.2 := by
    simp only [modeProfile, hm, hn, ↓reduceIte, a, c, k, frequency_neg, frequency_add, neg_add,
      character_add_left, Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [KPZ.spaceTimeMeasure_eq]
  simp_rw [mul_assoc]
  let U (s : ℝ) : ℂ := ↑(pastExp (a m) t s * pastExp (a n) r s)
  rw [integral_const_mul]
  change ((c m * c n : ℝ) : ℂ) * (∫ p : ℝ × Plane, U p.1 * character (k (-(m+n))) p.2
    ∂(volume : Measure ℝ).prod (volume.restrict (cell l))) = _
  rw [integral_prod_mul U (character (k (-(m+n)))), integral_character hl hlt]
  by_cases hmn : n = -m
  · have hs : -(m+n) = 0 := by rw [hmn, add_neg_cancel, neg_zero]
    rw [ite_eq_left hs, ite_eq_left ⟨hm, hmn⟩, hmn]
    have hlen := ENNReal.toReal_pos hl.ne' hlt.ne
    have hkpos : 0 < ‖k m‖ := lt_of_lt_of_le (by positivity) (frequency_norm_lower hl hlt hm)
    have ha : 0 < a m := by dsimp only [a]; positivity
    have han : a (-m) = a m := by simp [a, k, frequency_neg]
    dsimp only [U]
    rw [hmn, han]
    have hi (u : ℝ) : IntegrableOn (fun s => Real.exp ((2*a m)*s)) (Iio u) :=
      (integrableOn_exp_mul_Iic (by positivity : 0 < 2*a m) u).mono_set Iio_subset_Iic_self
    have hip : Integrable (fun s => pastExp (a m) t s * pastExp (a m) r s) := by
      have hh (s : ℝ) : pastExp (a m) t s * pastExp (a m) r s =
          (Iio (min t r)).indicator
            (fun v => Real.exp (-a m * (t+r)) * Real.exp ((2*a m)*v)) s := by
        by_cases ht : s < t <;> by_cases hr : s < r
        · rw [indicator_of_mem (show s ∈ Iio (min t r) from lt_min ht hr)]
          simp only [pastExp, ht, hr, ↓reduceIte, ← Real.exp_add]
          congr 1
          ring
        · simp [pastExp, ht, hr, lt_min_iff]
        · simp [pastExp, ht, hr, lt_min_iff]
        · simp [pastExp, ht, hr, lt_min_iff]
      simp_rw [hh]
      rw [integrable_indicator_iff measurableSet_Iio]
      exact (hi _).const_mul _
    have hcast := Complex.ofRealCLM.integral_comp_comm hip
    change (∫ s, ((pastExp (a m) t s * pastExp (a m) r s : ℝ) : ℂ)) =
      (∫ s, pastExp (a m) t s * pastExp (a m) r s : ℝ) at hcast
    rw [hcast, integral_pastExp_product ha]
    simp only [← Complex.ofReal_mul]
    congr 1
    dsimp only [a, c, k] at *
    rw [cutoffCoefficient_neg, cutoffCoefficient]
    rw [show -(N * ‖angularFrequency l m‖ ^ 2 / 2) * |t - r| =
        -N * ‖angularFrequency l m‖ ^ 2 * |t - r| / 2 by ring]
    field_simp [hlen.ne', hN.ne', hkpos.ne']

  · have hs : -(m+n) ≠ 0 := by
      exact fun h => hmn (eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h))
    simp only [hs, hmn, and_false, ↓reduceIte, mul_zero]

public theorem modeNoise_covariance [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N)
    (m n : Fin 2 → ℤ) (t r : ℝ) :
    (∫ ω, modeNoise η d hl hlt hN ξ m t ω * modeNoise η d hl hlt hN ξ n r ω ∂P) =
      if m ≠ 0 ∧ n = -m then
        ((cosineTransform η (d • angularFrequency l m) ^ 2 /
          (N * l.toReal ^ 2 * ‖angularFrequency l m‖ ^ 2) *
          Real.exp (-N * ‖angularFrequency l m‖ ^ 2 * |t-r| / 2) : ℝ) : ℂ)
      else 0 :=
  (modeNoise_product_integral hξ η d hl hlt hN m n t r).trans
    (modeProfile_covariance η d hl hlt hN m n t r)

public theorem modeNoise_mean [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) :
    (∫ ω, modeNoise η d hl hlt hN ξ m t ω ∂P) = 0 := by
  have hi := (memLp_modeNoise hξ η d hl hlt hN (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) m t).integrable one_le_two
  apply Complex.ext
  · change Complex.reCLM (∫ ω, modeNoise η d hl hlt hN ξ m t ω ∂P) = 0
    rw [← Complex.reCLM.integral_comp_comm hi]
    exact hξ.integral_eq_zero _
  · change Complex.imCLM (∫ ω, modeNoise η d hl hlt hN ξ m t ω ∂P) = 0
    rw [← Complex.imCLM.integral_comp_comm hi]
    exact hξ.integral_eq_zero _

end KPZ.Foundations.LinearField
