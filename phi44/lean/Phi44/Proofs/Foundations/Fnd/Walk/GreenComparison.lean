module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Phi44.Proofs.Foundations.Fnd.Walk.Symbol
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuum comparison for the sliced lattice resolvent

The exponential radial majorant gives a fourth-order error in paper line 795.
-/

open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology

namespace Phi44.Proofs

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)
private abbrev P := WithLp 2 (ℝ × E₂)

private theorem expCosIntegral {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (∫ t : ℝ, exp (-m * |t|) * cos (b * t)) = 2 * m / (m ^ 2 + b ^ 2) := by
  let a : ℂ := -(m : ℂ) + (b : ℂ) * Complex.I
  have ha : a.re = -m := by simp [a]
  have hain : a.re < 0 := ha ▸ neg_lt_zero.mpr hm
  have hc (t : ℝ) : (Complex.exp (a * t)).re = exp (-m * t) * cos (b * t) := by
    rw [Complex.exp_re]
    simp [a, Complex.mul_re, Complex.mul_im]
  have hi := congrArg Complex.re (integral_exp_mul_complex_Ioi hain 0)
  have hre : (∫ t in Ioi (0 : ℝ), (Complex.exp (a * t)).re) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (a * t)).re :=
    integral_re (integrableOn_exp_mul_complex_Ioi hain 0)
  rw [← hre] at hi
  simp only [hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, Complex.neg_re,
    one_div, Complex.inv_re, ha] at hi
  have hs : Complex.normSq a = m ^ 2 + b ^ 2 := by
    rw [Complex.normSq_apply, ha, show a.im = b by simp [a]]
    ring
  rw [hs] at hi
  have he (t : ℝ) : cos (b * |t|) = cos (b * t) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, mul_neg, cos_neg]
  calc
    _ = ∫ t : ℝ, (fun r => exp (-m * r) * cos (b * r)) |t| :=
      integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [he t])
    _ = _ := by
      rw [integral_comp_abs (f := fun r => exp (-m * r) * cos (b * r))]
      change 2 * (∫ t in Ioi (0 : ℝ), exp (-m * t) * cos (b * t)) = _
      rw [hi]
      ring

private theorem radialSliceIoi {m : ℝ} (hm : 0 < m) (s : ℝ) :
    (∫ r in Ioi (0 : ℝ), r * (exp (-m * √(s ^ 2 + r ^ 2)) / (2 * √(s ^ 2 + r ^ 2)))) =
      exp (-m * |s|) / (2 * m) := by
  let g (r : ℝ) := - exp (-m * √(s ^ 2 + r ^ 2)) / (2 * m)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      HasDerivAt g (r * (exp (-m * √(s ^ 2 + r ^ 2)) / (2 * √(s ^ 2 + r ^ 2)))) r := by
    have hr' : 0 < r := hr
    have hpos : 0 < s ^ 2 + r ^ 2 := by positivity
    have hp : HasDerivAt (fun x : ℝ => s ^ 2 + x ^ 2) (2 * r) r := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        using ((hasDerivAt_id r).pow 2).const_add (s ^ 2)
    have h := (hp.sqrt hpos.ne').const_mul (-m)
    convert h.exp.neg.div_const (2 * m) using 1
    field_simp [hm.ne', (sqrt_pos.2 hpos).ne']
  have ht : Tendsto (fun r : ℝ => √(s ^ 2 + r ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun r => le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg s))) tendsto_id
  have hg : Tendsto g atTop (𝓝 0) := by
    have he := tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))
    simpa [g, Function.comp_def] using he.neg.div_const (2 * m)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd
    (fun r (hr : 0 < r) => by positivity) hg]
  simp [g, sqrt_sq_eq_abs, neg_div]

private theorem radialSlice {m : ℝ} (hm : 0 < m) (s : ℝ) :
    (∫ q : E₂, exp (-m * √(s ^ 2 + ‖q‖ ^ 2)) / (2 * √(s ^ 2 + ‖q‖ ^ 2))) =
      π / m * exp (-m * |s|) := by
  rw [integral_fun_norm_addHaar volume (fun r => exp (-m * √(s ^ 2 + r ^ 2)) /
    (2 * √(s ^ 2 + r ^ 2)))]
  have hv : (volume : Measure E₂).real (Metric.ball 0 1) = π := by
    simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  simp only [finrank_euclideanSpace_fin, hv, Nat.reduceSub, pow_one, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, radialSliceIoi hm]
  ring

/-- Integrability of the radial kernel in the three-dimensional continuum inversion. -/
public theorem greenContinuumSlice_integrable {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) => exp (-m * ‖p‖) / (2 * ‖p‖)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => exp (-m * r) / (2 * r))]
  have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := m)
    (by norm_num) one_pos hm).const_mul (1 / 2)
  apply (integrableOn_congr_fun _ measurableSet_Ioi).mp hi
  intro r (hr : 0 < r)
  simp only [Real.rpow_one, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  field_simp [hr.ne']

private theorem productSlice {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (∫ p : P, cos (b * p.fst) * (exp (-m * ‖p‖) / (2 * ‖p‖))) =
      2 * π / (m ^ 2 + b ^ 2) := by
  let f (p : P) := cos (b * p.fst) * (exp (-m * ‖p‖) / (2 * ‖p‖))
  have hd : Module.finrank ℝ P = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E₂)).finrank_eq, Module.finrank_prod]
    simp
  have hi : Integrable f := by
    have hg : Integrable (fun p : P => exp (-m * ‖p‖) / (2 * ‖p‖)) := by
      rw [integrable_fun_norm_addHaar volume (f := fun r => exp (-m * r) / (2 * r))]
      have h := (integrable_fun_norm_addHaar (volume : Measure E₃)
        (f := fun r => exp (-m * r) / (2 * r))).mp (greenContinuumSlice_integrable hm)
      simpa only [hd, finrank_euclideanSpace_fin] using h
    have hm₁ : Continuous (fun p : P => cos (b * p.fst)) :=
      continuous_cos.comp (continuous_const.mul (WithLp.continuous_fst 2 ℝ E₂))
    have hm₂ : Measurable (fun p : P => exp (-m * ‖p‖) / (2 * ‖p‖)) :=
      (by fun_prop : Measurable (fun p : P => exp (-m * ‖p‖))).div (by fun_prop)
    apply hg.mono' (hm₁.measurable.mul hm₂).aestronglyMeasurable
    filter_upwards with p
    have hpos : 0 ≤ exp (-m * ‖p‖) / (2 * ‖p‖) := by positivity
    change ‖f p‖ ≤ _
    simpa only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
      using mul_le_of_le_one_left hpos (abs_cos_le_one (b * p.fst))
  let e := MeasurableEquiv.toLp 2 (ℝ × E₂)
  have hmp : MeasurePreserving e volume volume := WithLp.volume_preserving_toLp ℝ E₂
  have hnorm (p : ℝ × E₂) : ‖e p‖ = √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← sqrt_sq (norm_nonneg (e p)), WithLp.prod_norm_sq_eq_of_L2]
    simp [e, Real.norm_eq_abs]
  change (∫ p, f p) = _
  rw [← hmp.integral_comp e.measurableEmbedding f]
  have hip : Integrable (fun p : ℝ × E₂ => f (e p)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [Measure.volume_eq_prod ℝ E₂] at hip ⊢
  rw [integral_prod _ hip]
  simp only [f, hnorm]
  change (∫ s : ℝ, ∫ q : E₂,
    cos (b * s) * (exp (-m * √(s ^ 2 + ‖q‖ ^ 2)) / (2 * √(s ^ 2 + ‖q‖ ^ 2)))) = _
  simp_rw [integral_const_mul, radialSlice hm, show ∀ s : ℝ,
    cos (b * s) * (π / m * exp (-m * |s|)) = (π / m) * (exp (-m * |s|) * cos (b * s)) by
      intro s; ring]
  rw [integral_const_mul, expCosIntegral hm]
  field_simp [hm.ne']

/-- The three-dimensional continuum cosine integral with unnormalized Lebesgue measure. -/
public theorem greenContinuumSlice_integral {m : ℝ} (hm : 0 < m) (y : EuclideanSpace ℝ (Fin 3)) :
    (∫ p : EuclideanSpace ℝ (Fin 3), cos ⟪y, p⟫ * (exp (-m * ‖p‖) / (2 * ‖p‖))) =
      2 * π / (m ^ 2 + ‖y‖ ^ 2) := by
  have hd : Module.finrank ℝ P = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E₂)).finrank_eq, Module.finrank_prod]
    simp
  let e : E₃ ≃ₗᵢ[ℝ] P :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).equiv (stdOrthonormalBasis ℝ P) (finCongr hd.symm)
  let v : P := WithLp.toLp 2 (‖y‖, 0)
  have hv : ‖e y‖ = ‖v‖ := by simp [v, WithLp.norm_toLp_fst]
  let R : P ≃ₗᵢ[ℝ] P := (ℝ ∙ (e y - v))ᗮ.reflection
  let T := e.trans R
  have hT : T y = v := Submodule.reflection_sub hv
  let f (p : P) := cos (‖y‖ * p.fst) * (exp (-m * ‖p‖) / (2 * ‖p‖))
  have hf (p : E₃) : f (T p) = cos ⟪y, p⟫ * (exp (-m * ‖p‖) / (2 * ‖p‖)) := by
    have hinner : ‖y‖ * (T p).fst = ⟪y, p⟫ := by
      rw [← T.inner_map_map, hT, WithLp.prod_inner_apply]
      simp [v, mul_comm]
    simp only [f, hinner, LinearIsometryEquiv.norm_map]
  simp_rw [← hf]
  rw [T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding]
  exact productSlice hm _

private theorem angular_quartic_error (t : ℝ) :
    t ^ 2 - 4 * sin (t / 2) ^ 2 ≤ t ^ 4 / 12 := by
  calc
    _ = 4 * ((t / 2 - sin (t / 2)) * (t / 2 + sin (t / 2))) := by ring
    _ ≤ 4 * (|t / 2 - sin (t / 2)| * |t / 2 + sin (t / 2)|) := by
      rw [← abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ ≤ 4 * ((|t / 2| ^ 3 / 6) * (2 * |t / 2|)) := by
      have h := (abs_add_le (t / 2) (sin (t / 2))).trans
        (add_le_add_right (abs_sin_le_abs (x := t / 2)) _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (abs_sub_sin_le _) (by linarith only [h]) (abs_nonneg _) (by positivity)
    _ = |t| ^ 4 / 12 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]

private theorem sliced_radius_and_dispersion (p : EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i, |p i| ≤ π) :
    ‖p‖ ≤ 8 ∧ ‖p‖ ^ 2 / 4 ≤ walkDispersion (WithLp.ofLp p) ∧
      walkDispersion (WithLp.ofLp p) ≤ ‖p‖ ^ 2 ∧
      ‖p‖ ^ 2 - walkDispersion (WithLp.ofLp p) ≤ ‖p‖ ^ 4 := by
  have hr : ‖p‖ ^ 2 = ∑ i, p i ^ 2 := EuclideanSpace.real_norm_sq_eq p
  have hr₄ : ‖p‖ ^ 4 = (∑ i, p i ^ 2) ^ 2 := by rw [← hr]; ring
  refine ⟨?_, ?_, hr ▸ walkDispersion_le_sum_sq (WithLp.ofLp p), ?_⟩
  · have hb : ∑ i, p i ^ 2 ≤ ∑ _ : Fin 3, (4 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by simpa using (hp i).trans pi_lt_four.le)
    have h : ‖p‖ ^ 2 ≤ 8 ^ 2 := by rw [hr]; simpa using hb.trans (by norm_num)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h
  · have hl := mul_sum_sq_le_walkDispersion (WithLp.ofLp p) hp
    change (4 / π ^ 2) * (∑ i, p i ^ 2) ≤ _ at hl
    have hc : 1 / 4 ≤ 4 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr pi_lt_four.le) (show 0 ≤ 4 + π by positivity)]
    rw [hr, div_eq_inv_mul]
    simpa only [one_div] using
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hl
  · rw [walkDispersion, hr, hr₄, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin 3, p i ^ 4 / 12 := Finset.sum_le_sum fun i _ => angular_quartic_error (p i)
      _ ≤ ∑ i : Fin 3, (p i ^ 2) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← pow_mul]
        exact div_le_self (by positivity) (by norm_num)
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

private theorem green_arsinh_upper {t : ℝ} (ht : 0 ≤ t) : arsinh t ≤ t := by
  have hm : Monotone (fun u : ℝ => u - arsinh u) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun u => (hasDerivAt_id u).sub (hasDerivAt_arsinh u)) fun u => ?_
    have h : 1 ≤ √(1 + u ^ 2) := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  simpa only [arsinh_zero, sub_zero, sub_nonneg] using hm ht

private theorem green_arsinh_error {t : ℝ} (ht : 0 ≤ t) : t - arsinh t ≤ t ^ 3 := by
  have hm : Monotone (fun u : ℝ => arsinh u - u + u ^ 3) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun u => ((hasDerivAt_arsinh u).sub (hasDerivAt_id u)).add ((hasDerivAt_id u).pow 3))
      fun u => ?_
    have hb : 1 ≤ √(1 + u ^ 2) := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have hc : √(1 + u ^ 2) ≤ 1 + u ^ 2 := (sqrt_le_left (by positivity)).mpr (by
      nlinarith only [sq_nonneg u, sq_nonneg (u ^ 2)])
    have hd : 1 - u ^ 2 ≤ (√(1 + u ^ 2))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith only [hc, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hb)]
    change 0 ≤ (√(1 + u ^ 2))⁻¹ - 1 + 3 * u ^ 2 * 1
    nlinarith only [hd, sq_nonneg u]
  have h : 0 ≤ arsinh t - t + t ^ 3 := by simpa using hm ht
  linarith only [h]

private theorem green_arsinh_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) :
    t / 5 ≤ arsinh t := by
  have hm : MonotoneOn (fun u : ℝ => arsinh u - u / 5) (Icc 0 4) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 4)
      (continuous_arsinh.sub (continuous_id.div_const 5)).continuousOn
      (fun u _ => ((hasDerivAt_arsinh u).sub ((hasDerivAt_id u).div_const 5)).hasDerivWithinAt)
      fun u hu => ?_
    have hu' := mem_Icc.mp (interior_subset hu)
    have hb : √(1 + u ^ 2) ≤ 5 :=
      (sqrt_le_left (by norm_num)).mpr (by nlinarith only [mul_nonneg hu'.1 (sub_nonneg.mpr hu'.2), hu'.2])
    apply sub_nonneg.mpr
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hb]
  have h := hm (left_mem_Icc.mpr (by norm_num)) ht ht.1
  simpa only [arsinh_zero, zero_div, sub_zero, sub_nonneg] using h

private theorem green_slice_rate {r a : ℝ} (hr : 0 < r) (hr₈ : r ≤ 8)
    (hl : r ^ 2 / 4 ≤ a) (hu : a ≤ r ^ 2) (he : r ^ 2 - a ≤ r ^ 4) :
    r / 10 ≤ 2 * arsinh (√a / 2) ∧
      2 * arsinh (√a / 2) ≤ r ∧ r - 2 * arsinh (√a / 2) ≤ 2 * r ^ 3 := by
  have ha : 0 < a := (by positivity : 0 < r ^ 2 / 4).trans_le hl
  have hul : r / 2 ≤ √a := (le_sqrt (by positivity) ha.le).mpr (by linarith only [hl])
  have huu : √a ≤ r := (sqrt_le_left hr.le).mpr hu
  have hdiff : r - √a ≤ r ^ 3 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (r - √a) * r ≤ (r - √a) * (r + √a) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) (sub_nonneg.mpr huu)
      _ = r ^ 2 - a := by rw [mul_comm, ← sq_sub_sq, sq_sqrt ha.le]
      _ ≤ r ^ 3 * r := by linarith only [he]
  have h₀ : 0 ≤ √a / 2 := by positivity
  have h₁ := green_arsinh_upper h₀
  have h₂ := green_arsinh_error h₀
  have h₃ := green_arsinh_lower (show √a / 2 ∈ Icc (0 : ℝ) 4 from ⟨h₀, by linarith only [huu, hr₈]⟩)
  have hc : (√a / 2) ^ 3 ≤ r ^ 3 / 8 := by
    calc
      (√a / 2) ^ 3 ≤ (r / 2) ^ 3 := pow_le_pow_left₀ h₀ (by linarith only [huu]) 3
      _ = _ := by ring
  exact ⟨by linarith only [hul, h₃], by linarith only [huu, h₁],
    by linarith only [h₂, hc, hdiff, pow_nonneg hr.le 3]⟩

private theorem green_slice_amplitude {r a : ℝ} (hr : 0 < r)
    (hl : r ^ 2 / 4 ≤ a) (hu : a ≤ r ^ 2) (he : r ^ 2 - a ≤ r ^ 4) :
    |(2 * √a * √(1 + a / 4))⁻¹ - (2 * r)⁻¹| ≤ 2 * r := by
  have ha : 0 < a := (by positivity : 0 < r ^ 2 / 4).trans_le hl
  let u := √a
  let s := √(1 + a / 4)
  have hu₀ : 0 < u := sqrt_pos.2 ha
  have hul : r / 2 ≤ u := (le_sqrt (by positivity) ha.le).mpr (by linarith only [hl])
  have huu : u ≤ r := (sqrt_le_left hr.le).mpr hu
  have hsl : 1 ≤ s := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hsu : s ≤ 1 + a / 4 := (sqrt_le_left (by positivity)).mpr (by
    nlinarith only [ha.le, sq_nonneg a])
  have hs₀ : 0 < s := zero_lt_one.trans_le hsl
  have hdiff : r - u ≤ r ^ 3 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (r - u) * r ≤ (r - u) * (r + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu₀.le) (sub_nonneg.mpr huu)
      _ = r ^ 2 - a := by rw [mul_comm, ← sq_sub_sq]; change r ^ 2 - (√a) ^ 2 = _; rw [sq_sqrt ha.le]
      _ ≤ r ^ 3 * r := by linarith only [he]
  have hdist : |r - u * s| ≤ 2 * r ^ 3 := by
    rw [show r - u * s = (r - u) - u * (s - 1) by ring]
    apply (abs_sub_le (r - u) 0 (u * (s - 1))).trans
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr huu),
      abs_of_nonneg (mul_nonneg hu₀.le (sub_nonneg.mpr hsl))]
    have h : u * (s - 1) ≤ r * (r ^ 2 / 4) :=
      mul_le_mul huu (by linarith only [hsu, hu]) (sub_nonneg.mpr hsl) hr.le
    linarith only [hdiff, h, pow_nonneg hr.le 3]
  have hb : r ≤ 2 * u * s := (by linarith only [hul] : r ≤ 2 * u).trans
    (le_mul_of_one_le_right (by positivity) hsl)
  change |(2 * u * s)⁻¹ - (2 * r)⁻¹| ≤ _
  rw [show (2 * u * s)⁻¹ - (2 * r)⁻¹ = (r - u * s) / ((2 * u * s) * r) by
      field_simp [hu₀.ne', hs₀.ne', hr.ne']
    , abs_div, abs_of_pos (by positivity : 0 < (2 * u * s) * r), div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * r ^ 3 := hdist
    _ = (2 * r) * (r * r) := by ring
    _ ≤ _ := by gcongr

private theorem green_slice_exp_sub {m k r : ℝ} (hm : 0 ≤ m) (hk : k ≤ r) :
    0 ≤ exp (-m * k) - exp (-m * r) ∧
      exp (-m * k) - exp (-m * r) ≤ exp (-m * k) * (m * (r - k)) := by
  have he : exp (-m * r) = exp (-m * k) * exp (-(m * (r - k))) := by
    rw [← exp_add]
    congr 1
    ring
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hk)])), ?_⟩
  rw [he, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [one_sub_le_exp_neg (m * (r - k))]) (exp_nonneg _)

/-- Pointwise error after one angular coordinate is integrated, with a radial bound in
the three remaining momenta. -/
public theorem greenSlice_kernel_error (p : EuclideanSpace ℝ (Fin 3)) (hp₀ : p ≠ 0)
    (hp : ∀ i, |p i| ≤ π) {m : ℝ} (hm : 0 ≤ m) :
    let a := walkDispersion (WithLp.ofLp p)
    let r := ‖p‖
    |exp (-(2 * arsinh (√a / 2)) * m) / (2 * √a * √(1 + a / 4)) -
      exp (-m * r) / (2 * r)| ≤ (2 * r + m * r ^ 2) * exp (-(m / 10) * r) := by
  dsimp only
  let a := walkDispersion (WithLp.ofLp p)
  let r := ‖p‖
  let k := 2 * arsinh (√a / 2)
  let A := (2 * √a * √(1 + a / 4))⁻¹
  let B := (2 * r)⁻¹
  have hr : 0 < r := norm_pos_iff.mpr hp₀
  obtain ⟨hr₈, hl, hu, he⟩ := sliced_radius_and_dispersion p hp
  obtain ⟨hkₗ, hkᵤ, hkₑ⟩ := green_slice_rate hr hr₈ hl hu he
  have ha : |A - B| ≤ 2 * r := green_slice_amplitude hr hl hu he
  have hb : 0 ≤ B := by exact inv_nonneg.mpr (mul_nonneg (by norm_num) hr.le)
  obtain ⟨hpos, hdiff⟩ := green_slice_exp_sub hm hkᵤ
  have hexp : exp (-m * k) ≤ exp (-(m / 10) * r) := exp_le_exp.mpr (by
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr hkₗ)])
  have hB : B * (m * (r - k)) ≤ m * r ^ 2 := by
    calc
      _ ≤ B * (m * (2 * r ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkₑ hm) hb
      _ = _ := by dsimp only [B]; field_simp [hr.ne']
  change |exp (-k * m) / _ - exp (-m * r) / _| ≤ _
  rw [div_eq_mul_inv, div_eq_mul_inv, show -k * m = -m * k by ring]
  change |exp (-m * k) * A - exp (-m * r) * B| ≤ _
  rw [show exp (-m * k) * A - exp (-m * r) * B =
    exp (-m * k) * (A - B) + B * (exp (-m * k) - exp (-m * r)) by ring]
  calc
    _ ≤ |exp (-m * k) * (A - B)| + |B * (exp (-m * k) - exp (-m * r))| := abs_add_le ..
    _ ≤ exp (-m * k) * (2 * r) + exp (-m * k) * (m * r ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hb, abs_of_nonneg hpos]
      refine add_le_add (mul_le_mul_of_nonneg_left ha (exp_nonneg _)) ?_
      calc
        _ ≤ B * (exp (-m * k) * (m * (r - k))) := mul_le_mul_of_nonneg_left hdiff hb
        _ = exp (-m * k) * (B * (m * (r - k))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (exp_nonneg _)
    _ = (2 * r + m * r ^ 2) * exp (-m * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end Phi44.Proofs
