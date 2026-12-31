module

public import KPZ.Statements.Foundations.GeneralGaussian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Standard normal tail bounds

The estimates in Step 4 of the proof of Lemma 8.2, Step 1 of the proof of Lemma 8.4, and the
proofs of Lemma 9.1, Lemma 9.14 and Corollary 9.18
follow by comparing derivatives. For the lower exponential bound, completing
the square gives `x * √(2π) ≤ x² + 2 ≤ 2 exp(x²/2)`. Thus the difference
between the normal tail and `exp(-x²)/4` decreases to zero on the positive
half-line.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval

namespace KPZ.Foundations

private noncomputable abbrev normalPDF := gaussianPDFReal 0 1
private noncomputable abbrev normalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)
private noncomputable abbrev normalTail (x : ℝ) : ℝ := 1 - normalCDF x

private theorem normalPDF_eq (x : ℝ) :
    normalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  rw [normalPDF, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]

private theorem normalPDF_pos (x : ℝ) : 0 < normalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

private theorem exp_neg_sq_hasDerivAt (a x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / a))
      (-(2 * x) / a * Real.exp (-(x ^ 2) / a)) x := by
  convert ((((hasDerivAt_id x).pow 2).neg).div_const a).exp using 1
  all_goals try rfl
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

private theorem normalPDF_hasDerivAt (x : ℝ) :
    HasDerivAt normalPDF (-x * normalPDF x) x := by
  have h : normalPDF = _ := funext normalPDF_eq
  rw [h]
  convert (exp_neg_sq_hasDerivAt 2 x).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  all_goals first | rfl | ring

private theorem normalCDF_eq_integral (x : ℝ) : normalCDF x = ∫ y in Iic x, normalPDF y := by
  rw [normalCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => (normalPDF_pos y).le)]

private theorem normalCDF_hasDerivAt (x : ℝ) : HasDerivAt normalCDF (normalPDF x) x := by
  have hi := integrable_gaussianPDFReal 0 1
  have hc : Continuous normalPDF := continuous_iff_continuousAt.2 fun y =>
    (normalPDF_hasDerivAt y).continuousAt
  have h : normalCDF = fun z => normalCDF 0 + ∫ y in 0..z, normalPDF y := by
    funext z
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      normalCDF_eq_integral z, normalCDF_eq_integral 0, add_sub_cancel]
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

private theorem normalTail_hasDerivAt (x : ℝ) : HasDerivAt normalTail (-normalPDF x) x := by
  simpa only [zero_sub] using (normalCDF_hasDerivAt x).const_sub 1

private theorem normalTail_atTop : Tendsto normalTail atTop (𝓝 0) := by
  simpa only [sub_self] using (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1

private theorem normalTail_eq_integral (x : ℝ) : normalTail x = ∫ y in Ioi x, normalPDF y := by
  change 1 - normalCDF x = _
  rw [normalCDF, cdf_eq_real, ← probReal_univ (μ := gaussianReal 0 1),
    ← measureReal_compl measurableSet_Iic, compl_Iic, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => (normalPDF_pos y).le)]

private theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = normalTail x := by
  rw [normalCDF_eq_integral, normalTail_eq_integral, ← integral_comp_neg_Ioi]
  simp only [normalPDF_eq, neg_sq]

private theorem normalTail_zero : normalTail 0 = 1 / 2 := by
  have h := normalCDF_neg 0
  rw [neg_zero] at h
  change 1 - normalCDF 0 = _
  change normalCDF 0 = 1 - normalCDF 0 at h
  linarith

private theorem normalCDF_pos (x : ℝ) : 0 < normalCDF x :=
  (cdf_nonneg _ (x - 1)).trans_lt
    (strictMono_of_hasDerivAt_pos normalCDF_hasDerivAt normalPDF_pos (by linarith : x - 1 < x))

private theorem exp_neg_sq_atTop (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / a)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ 2 / a) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).atTop_div_const ha
  have hn : Tendsto (fun x : ℝ => -(x ^ 2 / a)) atTop atBot := tendsto_neg_atBot_iff.2 h
  convert Real.tendsto_exp_atBot.comp hn using 1
  funext x
  rw [Function.comp_apply, neg_div]

private theorem normalPDF_atTop : Tendsto normalPDF atTop (𝓝 0) := by
  rw [show normalPDF = _ from funext normalPDF_eq]
  simpa only [mul_zero] using
    (exp_neg_sq_atTop 2 (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹

private theorem normalMillsUpper (u : ℝ) (hu : 0 < u) : normalTail u ≤ normalPDF u / u := by
  let D (x : ℝ) := normalTail x - normalPDF x / x
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt D (normalPDF x / x ^ 2) x := by
    convert (normalTail_hasDerivAt x).sub
      ((normalPDF_hasDerivAt x).div (hasDerivAt_id x) hx.ne') using 1
    all_goals first | rfl | (simp only [id_eq]; field_simp; ring)
  have hmono : MonotoneOn D (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun x hx => (hd hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hd hx).deriv]
      exact div_nonneg (normalPDF_pos x).le (sq_nonneg _)
  have hlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D, div_eq_mul_inv, mul_zero, sub_zero] using
      normalTail_atTop.sub (normalPDF_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  exact sub_nonpos.mp (ge_of_tendsto hlim ((eventually_ge_atTop u).mono fun x hx =>
    hmono hu (hu.trans_le hx) hx))

private theorem normalMillsLower (u : ℝ) :
    u / (1 + u ^ 2) * normalPDF u ≤ normalTail u := by
  let D (x : ℝ) := normalTail x - x / (1 + x ^ 2) * normalPDF x
  have hd (x : ℝ) : HasDerivAt D (-(2 * normalPDF x) / (1 + x ^ 2) ^ 2) x := by
    have hden := ((hasDerivAt_id x).pow 2).const_add 1
    have hx : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    convert (normalTail_hasDerivAt x).sub
      (((hasDerivAt_id x).div hden hx).mul (normalPDF_hasDerivAt x)) using 1
    all_goals try rfl
    simp only [Pi.div_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
    ring
  have hanti : Antitone D := antitone_of_hasDerivAt_nonpos hd fun x =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by norm_num)
      (normalPDF_pos x).le)) (sq_nonneg _)
  have hratio : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact div_nonneg hx (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx' : 0 < x := zero_lt_one.trans_le hx
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hx']
      nlinarith only
  have hlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D, mul_zero, sub_zero] using normalTail_atTop.sub (hratio.mul normalPDF_atTop)
  exact sub_nonneg.mp (le_of_tendsto hlim ((eventually_ge_atTop u).mono fun _ hx =>
    hanti hx))

private theorem normalTail_le_exp (u : ℝ) (hu : 0 ≤ u) :
    normalTail u ≤ Real.exp (-(u ^ 2) / 2) / 2 := by
  let D (x : ℝ) := normalTail x * Real.exp (x ^ 2 / 2)
  have hd (x : ℝ) :
      HasDerivAt D ((normalTail x * x - normalPDF x) * Real.exp (x ^ 2 / 2)) x := by
    convert (normalTail_hasDerivAt x).mul ((((hasDerivAt_id x).pow 2).div_const 2).exp) using 1
    all_goals try rfl
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hanti : AntitoneOn D (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx' : 0 < x := hx
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((le_div_iff₀ hx').mp (normalMillsUpper x hx'))) (Real.exp_pos _).le
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  change normalTail u * Real.exp (u ^ 2 / 2) ≤ normalTail 0 * Real.exp ((0 : ℝ) ^ 2 / 2) at h
  rw [normalTail_zero] at h
  norm_num at h
  rw [neg_div, Real.exp_neg, inv_eq_one_div, div_div, mul_comm, ← div_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

private theorem exp_le_normalTail (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-(u ^ 2)) / 4 ≤ normalTail u := by
  let D (x : ℝ) := normalTail x - Real.exp (-(x ^ 2)) / 4
  have hd (x : ℝ) :
      HasDerivAt D (x / 2 * Real.exp (-(x ^ 2)) - normalPDF x) x := by
    convert (normalTail_hasDerivAt x).sub
      ((exp_neg_sq_hasDerivAt 1 x).div_const 4) using 1
    · funext y
      simp only [D, Pi.sub_apply, div_eq_mul_inv, inv_one, mul_one]
    · simp only [div_one]
      ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hanti : AntitoneOn D (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv, sub_nonpos, normalPDF_eq]
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
      have hpoly : x * Real.sqrt (2 * Real.pi) ≤ x ^ 2 + 2 := by
        nlinarith only [sq_nonneg (x - Real.sqrt (2 * Real.pi) / 2), hsq, Real.pi_lt_four]
      have he : x * Real.sqrt (2 * Real.pi) / 2 ≤ Real.exp (x ^ 2 / 2) := by
        linarith only [hpoly, Real.add_one_le_exp (x ^ 2 / 2)]
      have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(x ^ 2))).le
      rw [← Real.exp_add, show x ^ 2 / 2 + -(x ^ 2) = -(x ^ 2) / 2 by ring] at h
      rw [inv_mul_eq_div, le_div_iff₀ hs]
      convert h using 1
      ring
  have hlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D, div_one, zero_div, sub_zero] using
      normalTail_atTop.sub ((exp_neg_sq_atTop 1 (by norm_num)).div_const 4)
  exact sub_nonneg.mp (le_of_tendsto hlim ((eventually_ge_atTop u).mono fun _ hx =>
    hanti hu (hu.trans hx) hx))

private theorem normalCDF_log_concave : ConcaveOn ℝ univ (fun x => Real.log (normalCDF x)) := by
  have hlog (x : ℝ) : HasDerivAt (fun y => Real.log (normalCDF y))
      (normalPDF x / normalCDF x) x :=
    (normalCDF_hasDerivAt x).log (normalCDF_pos x).ne'
  have hratio (x : ℝ) : HasDerivAt (fun y => normalPDF y / normalCDF y)
      (-(normalPDF x * (x * normalCDF x + normalPDF x)) / normalCDF x ^ 2) x := by
    convert (normalPDF_hasDerivAt x).div (normalCDF_hasDerivAt x) (normalCDF_pos x).ne' using 1
    ring
  have hderiv : deriv (fun y => Real.log (normalCDF y)) = fun y => normalPDF y / normalCDF y :=
    funext fun x => (hlog x).deriv
  refine concaveOn_univ_of_deriv2_nonpos (fun x => (hlog x).differentiableAt)
    (hderiv ▸ fun x => (hratio x).differentiableAt) ?_
  intro x
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv, (hratio x).deriv]
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (normalPDF_pos x).le ?_))
    (sq_nonneg _)
  by_cases hx : 0 ≤ x
  · exact add_nonneg (mul_nonneg hx (normalCDF_pos x).le) (normalPDF_pos x).le
  · have hx' : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
    have h := (le_div_iff₀ hx').mp (normalMillsUpper (-x) hx')
    rw [← normalCDF_neg, neg_neg, normalPDF_eq (-x), neg_sq, ← normalPDF_eq] at h
    linarith only [h]

/-- Mills' bounds, exponential estimates, and log-concavity of the standard normal CDF. -/
theorem gaussianTail : GaussianTail.Stmt :=
  ⟨fun u hu => ⟨normalMillsLower u, normalMillsUpper u hu⟩,
    fun u hu => ⟨normalTail_le_exp u hu, exp_le_normalTail u hu⟩, normalCDF_log_concave⟩

end KPZ.Foundations
