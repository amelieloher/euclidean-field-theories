module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Calculus.Deriv.Basic
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Deviation and concentration estimates from the median bounds

A uniform bound on the derivative of the CDF bounds interval probabilities.
The exponential tail controls the centered second moment, and an interval
around the mean gives the lower deviation bound of Step 4 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

/-- A nonnegative observation with a unit-prefactor exponential tail has second moment at
most `16 / k^2`. -/
public theorem second_moment_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hy : ∀ ω, 0 ≤ Y ω) {k : ℝ} (hk : 0 < k)
    (ht : ∀ u : ℝ, 0 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (Real.exp (-k * u))) :
    MemLp Y 2 P ∧ (∫ ω, Y ω ^ 2 ∂P) ≤ 16 / k ^ 2 := by
  let G := fun ω => Real.exp (k / 2 * Y ω)
  have hg (ω : Ω) : 0 ≤ G ω := (Real.exp_pos _).le
  have hm : Measurable G := (hY.const_mul (k / 2)).exp
  have hex : (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) ≤ 2 := by
    have hh := lintegral_exp_le_of_tail hY hy zero_le_one (k := k) (r := k / 2) (by linarith)
      (by linarith) (fun u hu => by simpa only [one_mul] using ht u hu)
    have he : 1 + 1 * (k / 2) / (k - k / 2) = 2 := by
      field_simp [hk.ne']
      ring
    rw [he] at hh
    simpa only [G, ENNReal.ofReal_ofNat] using hh
  have hGi : Integrable G P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (hg _)]
    exact hex.trans_lt (by simp)⟩
  have hGint : (∫ ω, G ω ∂P) ≤ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hg)] at hex
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (by simpa using hex)
  have hsq (ω : Ω) : Y ω ^ 2 ≤ 8 / k ^ 2 * G ω := by
    have hh := Real.pow_div_factorial_le_exp (k / 2 * Y ω) (mul_nonneg (by positivity) (hy ω)) 2
    norm_num at hh
    have he : (k / 2 * Y ω) ^ 2 / 2 = k ^ 2 * Y ω ^ 2 / 8 := by ring
    rw [he] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
    have hh' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hh
    change k ^ 2 * Y ω ^ 2 ≤ G ω * 8 at hh'
    nlinarith only [hh']
  have hi : Integrable (fun ω => Y ω ^ 2) P :=
    (hGi.const_mul (8 / k ^ 2)).mono' (hY.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq ω)
  refine ⟨(memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hi, ?_⟩
  calc
    _ ≤ ∫ ω, 8 / k ^ 2 * G ω ∂P := integral_mono hi (hGi.const_mul _) hsq
    _ ≤ 8 / k ^ 2 * 2 := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hGint (by positivity)
    _ = _ := by ring

/-- On an atomless law, a uniform derivative bound on the CDF gives an interval bound. -/
public theorem measureReal_Icc_le_of_cdf_deriv (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {f : ℝ → ℝ} {k : ℝ} (hf : ∀ z, f z ≤ k)
    (hd : ∀ z, HasDerivAt (cdf Q : ℝ → ℝ) (f z) z) {a b : ℝ} (hab : a ≤ b) :
    Q.real (Icc a b) ≤ k * (b - a) := by
  have he : Q.real (Icc a b) = cdf Q b - cdf Q a := by
    rw [measureReal_congr Ioc_ae_eq_Icc.symm]
    have h := (cdf Q).measure_Ioc a b
    rw [measure_cdf] at h
    change (Q (Ioc a b)).toReal = _
    rw [h, ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf Q hab))]
  let G := fun x => cdf Q x - k * x
  have hGd (z : ℝ) : HasDerivAt G (f z - k) z := by
    have hh := (hd z).sub ((hasDerivAt_id z).const_mul k)
    simpa only [mul_one, id_eq, Pi.sub_def, G] using hh
  have hG : Antitone G := antitone_of_deriv_nonpos (fun z => (hGd z).differentiableAt)
    (fun z => by rw [(hGd z).deriv]; exact sub_nonpos.mpr (hf z))
  rw [he]
  have h := hG hab
  change cdf Q b - k * b ≤ cdf Q a - k * a at h
  linarith only [h]

/-- At least half the mass lies outside the interval of radius `1/(4k)` about any point. -/
public theorem abs_deviation_lower (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℝ} (hk : 0 < k) (hconc : ∀ a b, a ≤ b → Q.real (Icc a b) ≤ k * (b - a))
    (m : ℝ) (hI : Integrable (fun x => |x - m|) Q) :
    1 / (8 * k) ≤ ∫ x, |x - m| ∂Q := by
  let r := 1 / (4 * k)
  let J := Icc (m - r) (m + r)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hJ : Q.real J ≤ 1 / 2 := by
    have hh := hconc (m - r) (m + r) (by linarith only [hr])
    have he : k * (m + r - (m - r)) = 1 / 2 := by
      unfold r
      field_simp [hk.ne']
      ring
    rw [he] at hh
    exact hh
  have hJ' : (1 / 2 : ℝ) ≤ Q.real Jᶜ := by
    rw [probReal_compl_eq_one_sub measurableSet_Icc]
    linarith only [hJ]
  have hi : Integrable (Jᶜ.indicator (fun _ => r)) Q :=
    (integrable_const r).indicator measurableSet_Icc.compl
  calc
    _ = r * (1 / 2) := by unfold r; ring
    _ ≤ r * Q.real Jᶜ := mul_le_mul_of_nonneg_left hJ' hr.le
    _ = ∫ x, Jᶜ.indicator (fun _ => r) x ∂Q := by
      rw [integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono hi hI fun x => by
      by_cases hx : x ∈ J
      · rw [indicator_of_notMem (show x ∉ Jᶜ from not_not_intro hx)]
        exact abs_nonneg _
      · rw [indicator_of_mem (show x ∈ Jᶜ from hx)]
        by_contra! h
        have h' := abs_lt.mp h
        exact hx ⟨by linarith only [h'.1], by linarith only [h'.2]⟩

end KPZ.TailsHeight
