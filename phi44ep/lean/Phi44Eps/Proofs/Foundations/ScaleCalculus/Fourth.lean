module

public import Phi44Eps.Statements.Foundations.FndB.ScaleCalculus
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Derivative
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Limit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fourth moment along the scales

Proof of `ScaleFourthMoment.Stmt`, which replaces the inequality of Burkholder, Davis and Gundy (paper `paper/phi44eps.tex`, line 9212). Let `m = 𝔼[F(h_s)] = f_R(h)` and
`y(r) = 𝔼[(f_r(h_r) - m)⁴]`. The formula of Itô and the inequality of Cauchy and Schwarz give `-(y^{1/2})' ≤ 3q`, and `y(R) = 0`, so `y(r)^{1/2} ≤ 3 ∫_s^R q` (`sqrt_moment_le`). The function `F` is only
measurable. For `r ↓ s` we use `x⁴ ≥ 4a³x - 3a⁴`: for continuous `a` with compact support the mean of the right side at `x = f_r(h_r) - m`, `a = a(h_r)` converges by `tendsto_test`, and `a` is then an
approximation of `F - m` in `L⁴`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology

public section

namespace Phi44Eps.Proofs

open Scale GaussianParts

/-! ### Elementary facts -/

private theorem fourth_ge (x a : ℝ) : 4 * a ^ 3 * x - 3 * a ^ 4 ≤ x ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (x - a)) (add_nonneg (sq_nonneg (x + a)) (mul_nonneg zero_le_two (sq_nonneg a)))]

private theorem fourth_le {e : ℝ} (he : 0 < e) (x a : ℝ) : (1 - e) * x ^ 4 ≤ 4 * a ^ 3 * x - 3 * a ^ 4 + (25 / e + 7) * (x - a) ^ 4 := by
  obtain ⟨d, rfl⟩ : ∃ d, a = x - d := ⟨x - a, by ring⟩
  have h1 : 10 * (x ^ 2 * d ^ 2) ≤ e * x ^ 4 + 25 / e * d ^ 4 := by
    have h2 : e * x ^ 4 + 25 / e * d ^ 4 - 10 * (x ^ 2 * d ^ 2) = e * (x ^ 2 - 5 / e * d ^ 2) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg he.le (sq_nonneg (x ^ 2 - 5 / e * d ^ 2))]
  have h3 : 4 * (x - d) ^ 3 * x - 3 * (x - d) ^ 4 = x ^ 4 - d ^ 2 * (6 * x ^ 2 - 8 * x * d + 3 * d ^ 2) := by ring
  have h4 : d ^ 2 * (6 * x ^ 2 - 8 * x * d + 3 * d ^ 2) ≤ 10 * (x ^ 2 * d ^ 2) + 7 * d ^ 4 := by nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (x + d))]
  rw [h3, show x - (x - d) = d by ring]
  linarith

private theorem cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (mu : AEStronglyMeasurable u μ)
    (mv : AEStronglyMeasurable v μ) (iu : Integrable (fun x => u x ^ 2) μ) (iv : Integrable (fun x => v x ^ 2) μ) :
    ∫ x, u x * v x ∂μ ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two (ae_of_all _ hu) (ae_of_all _ hv)
    (by simpa using (memLp_two_iff_integrable_sq mu).2 iu) (by simpa using (memLp_two_iff_integrable_sq mv).2 iv)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private theorem deriv_fourth (m : ℝ) : deriv (deriv fun x : ℝ => (x - m) ^ 4) = fun x => 12 * (x - m) ^ 2 := by
  have h1 : deriv (fun x : ℝ => (x - m) ^ 4) = fun x => 4 * (x - m) ^ 3 := funext fun x => by
    simp
  rw [h1]
  funext x
  refine ((((hasDerivAt_id x).sub_const m).pow 3).const_mul 4).deriv.trans ?_
  simp
  ring

private theorem cont_pow {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y → ℝ} {S : Set (ℝ × Y)} (m : ℝ) (n : ℕ) (h : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry fun t k => (f t k - m) ^ n) S := fun p hp => ((h p hp).sub_const m).pow n

private theorem cont_sq {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y → ℝ} {S : Set (ℝ × Y)} (h : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry fun t k => f t k ^ 2) S := fun p hp => (h p hp).pow 2

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam s : ℝ}

theorem Scale.scaleGradientSq_nonneg (F : TorusField N × TorusField N → ℝ) (t : ℝ) (k : TorusField N) : 0 ≤ scaleGradientSq N ε g lam s F t k := by
  unfold scaleGradientSq sqNorm
  positivity

/-! ### The bound for `r > s` -/

/-- At the length `R` the mean of `F(h_s)` is a number, and the fourth moment is zero. -/
private theorem moment_top (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {R : ℝ} (hsR : s < R) (h : TorusField N) {F : TorusField N → ℝ} (hF : Measurable F)
    (sF : Small (univ : Set Unit) fun _ => F) :
    ∫ k, (scaleMean N ε g lam s (fun p => F p.2) R k - ∫ k', F k' ∂torusObsLaw N ε g lam s (.ofReal R) h) ^ 4 ∂torusObsLaw N ε g lam R (.ofReal R) h = 0 := by
  have hR := hs.trans hsR
  obtain ⟨⟨cf, sf⟩, -⟩ := scale_data (lam := lam) hε hε1 hg hs hsR le_rfl (good_snd hF sF)
  have mem : R ∈ Icc R R := left_mem_Icc.2 le_rfl
  have h1 := ((continuousOn_obsMean (lam := lam) hε hε1 hg hR le_rfl le_rfl h
    (v := fun t k => (scaleMean N ε g lam s (fun p => F p.2) t k - ∫ k', F k' ∂torusObsLaw N ε g lam s (.ofReal R) h) ^ 4) (cont_pow _ 4 cf)
    ((sf.sub (Small.const _)).pow 4)).1 R mem).2
  have h2 : scaleMean N ε g lam s (fun p => F p.2) R h = ∫ k', F k' ∂torusObsLaw N ε g lam s (.ofReal R) h := by
    rw [scaleMean, torusObsLaw, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
  rw [h1]
  simp [windowRoot_self ε hR, h2]

/-- **The differential inequality**: `y(r)^{1/2} ≤ 3 ∫_s^R q`. -/
private theorem sqrt_moment_le (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {R : ℝ} (h : TorusField N) {F : TorusField N → ℝ} (hF : Measurable F)
    (sF : Small (univ : Set Unit) fun _ => F) {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo s R))
    (hqF : ∀ t ∈ Ioo s R, rate ε t * √(∫ k, scaleGradientSq N ε g lam s (fun p => F p.2) t k ^ 2 ∂torusObsLaw N ε g lam t (.ofReal R) h) ≤ q t) {r : ℝ} (hr : r ∈ Ioo s R) :
    √(∫ k, (scaleMean N ε g lam s (fun p => F p.2) r k - ∫ k', F k' ∂torusObsLaw N ε g lam s (.ofReal R) h) ^ 4 ∂torusObsLaw N ε g lam r (.ofReal R) h) ≤ 3 * ∫ t in Ioo s R, q t := by
  have hG := good_snd hF sF
  set f := scaleMean N ε g lam s fun p => F p.2 with hf
  set D := scaleGradientSq N ε g lam s fun p => F p.2 with hD
  set m := ∫ k', F k' ∂torusObsLaw N ε g lam s (.ofReal R) h with hm
  set y : ℝ → ℝ := fun t => ∫ k, (f t k - m) ^ 4 ∂torusObsLaw N ε g lam t (.ofReal R) h with hy
  obtain ⟨⟨cf, sf⟩, cD, sD⟩ := scale_data (lam := lam) hε hε1 hg hs hr.1 hr.2.le hG
  have hr0 := hs.trans hr.1
  have h4 := continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hr.2.le le_rfl h (v := fun t k => (f t k - m) ^ 4) (cont_pow m 4 cf) ((sf.sub (Small.const _)).pow 4)
  have hD2 := (continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hr.2.le le_rfl h (v := fun t k => D t k ^ 2) (cont_sq cD) (sD.pow 2)).1
  have h2 := (continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hr.2.le le_rfl h (v := fun t k => (f t k - m) ^ 2) (cont_pow m 2 cf) ((sf.sub (Small.const _)).pow 2)).1
  have h1 := (continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hr.2.le le_rfl h (v := D) cD sD).1
  have y0 (t : ℝ) : 0 ≤ y t := integral_nonneg fun k => by positivity
  have yR : y R = 0 := moment_top hε hε1 hg hs (hr.1.trans hr.2) h hF sF
  have hq0 : ∀ t ∈ Ioo s R, 0 ≤ q t := fun t ht => (mul_nonneg (rate_pos hε hε1 (hs.trans ht.1)).le (Real.sqrt_nonneg _)).trans (hqF t ht)
  have hQ : 0 ≤ ∫ t in Ioo s R, q t := setIntegral_nonneg measurableSet_Ioo hq0
  -- the derivative of `y`
  have hd (t : ℝ) (ht : t ∈ Ioo r R) : HasDerivAt y (-(1 / 2 * (rate ε t * ∫ k, 12 * (f t k - m) ^ 2 * D t k ∂torusObsLaw N ε g lam t (.ofReal R) h))) t := by
    have h := hasDerivAt_functional (Ψ := fun x : ℝ => (x - m) ^ 4) hε hε1 hg lam h hs hr.1 le_rfl hG (by fun_prop) (by
      refine ⟨12 * (1 + |m|) ^ 2, 2, fun x => ?_⟩
      rw [deriv_fourth, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), mul_assoc, ← mul_pow, abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2) (by norm_num)
      nlinarith [abs_nonneg x, abs_nonneg m, mul_nonneg (abs_nonneg x) (abs_nonneg m)]) ht
    rwa [deriv_fourth] at h
  have hcs (t : ℝ) (ht : t ∈ Ioo r R) : 1 / 2 * (rate ε t * ∫ k, 12 * (f t k - m) ^ 2 * D t k ∂torusObsLaw N ε g lam t (.ofReal R) h) ≤ 6 * √(y t) * q t := by
    have htK : t ∈ Icc r R := ⟨ht.1.le, ht.2.le⟩
    have hts : t ∈ Ioo s R := ⟨hr.1.trans ht.1, ht.2⟩
    have c1 := cauchy_schwarz (μ := torusObsLaw N ε g lam t (.ofReal R) h) (u := fun k => (f t k - m) ^ 2) (v := D t) (fun k => sq_nonneg _) (scaleGradientSq_nonneg _ t)
      (h2 t htK).1.aestronglyMeasurable (h1 t htK).1.aestronglyMeasurable (by simpa only [← pow_mul] using (h4.1 t htK).1) (hD2 t htK).1
    simp only [← pow_mul] at c1
    have c2 : ∫ k, 12 * (f t k - m) ^ 2 * D t k ∂torusObsLaw N ε g lam t (.ofReal R) h = 12 * ∫ k, (f t k - m) ^ 2 * D t k ∂torusObsLaw N ε g lam t (.ofReal R) h := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun k => mul_assoc _ _ _)
    rw [c2]
    have c3 := mul_le_mul_of_nonneg_left c1 (rate_pos hε hε1 (hs.trans hts.1)).le
    have c4 := mul_le_mul_of_nonneg_left (hqF t hts) (Real.sqrt_nonneg (y t))
    have c5 : √(∫ k, (f t k - m) ^ (2 * 2) ∂torusObsLaw N ε g lam t (.ofReal R) h) = √(y t) := rfl
    rw [c5] at c3
    linarith
  refine le_of_forall_pos_le_add fun e he => ?_
  have hpos (t : ℝ) : 0 < y t + e ^ 2 := by linarith [y0 t, pow_pos he 2]
  have hφ : IntegrableOn (fun t => 3 * q t) (Icc r R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (hq.mono_set (Ioo_subset_Ioo_left hr.1.le)).const_mul 3
  have hI := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun t => -√(y t + e ^ 2)) (φ := fun t => 3 * q t) hr.2.le ((h4.2.add continuousOn_const).sqrt.neg)
    (fun t ht => (((hd t ht).add_const (e ^ 2)).sqrt (hpos t).ne').neg.hasDerivWithinAt) hφ fun t ht => by
      have hs0 : 0 < √(y t + e ^ 2) := Real.sqrt_pos.2 (hpos t)
      have hle : √(y t) ≤ √(y t + e ^ 2) := Real.sqrt_le_sqrt (by linarith [pow_pos he 2])
      have hqt := hq0 t ⟨hr.1.trans ht.1, ht.2⟩
      rw [← neg_div, neg_neg, div_le_iff₀ (by positivity)]
      nlinarith [hcs t ht, mul_le_mul_of_nonneg_right hle hqt]
  rw [yR, zero_add, Real.sqrt_sq he.le, intervalIntegral.integral_of_le hr.2.le, integral_Ioc_eq_integral_Ioo, integral_const_mul] at hI
  have hmono : ∫ t in Ioo r R, q t ≤ ∫ t in Ioo s R, q t :=
    setIntegral_mono_set hq ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hq0)) (Ioo_subset_Ioo_left hr.1.le).eventuallyLE
  have hle : √(y r) ≤ √(y r + e ^ 2) := Real.sqrt_le_sqrt (by linarith [pow_pos he 2])
  linarith

/-! ### The limit `r ↓ s` -/

/-- **The fourth moment along the scales.** -/
theorem scaleFourthMoment : Phi44Eps.ScaleFourthMoment.Stmt := by
  intro N _ ε g lam s R h hε hε5 hfp hs hsR F q hF hFg hq hqF μ
  have hε1 : ε < 1 := by linarith
  have hg := hfp.1
  have hR := hs.trans hsR
  obtain ⟨C, hC⟩ := hFg
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (Real.exp_pos _)
  have sF : Small (univ : Set Unit) fun _ => F := fun δ hδ => by
    obtain ⟨D, h0, hD⟩ := (good_of_expGrowth (F := fun p : TorusField N × TorusField N => F p.2) (hF.comp measurable_snd) (C := C) fun p => (hC p.2).trans (by
      gcongr
      exact norm_snd_le p)).2 δ hδ
    exact ⟨D * Real.exp (D * quadWeight (0 : TorusField N)), by positivity, fun _ _ k => (hD (0, k)).trans_eq (by rw [Real.exp_add, mul_assoc])⟩
  have hle : ENNReal.ofReal s ≤ .ofReal R := ENNReal.ofReal_le_ofReal hsR.le
  set m := ∫ k', F k' ∂μ with hm
  have hφ : Measurable fun k => F k - m := hF.sub_const m
  have sφ : Small (univ : Set Unit) fun _ k => F k - m := sF.sub (Small.const m)
  have hint {G : TorusField N → ℝ} (hG : Measurable G) (sG : Small (univ : Set Unit) fun _ => G) : Integrable G μ := (integral_obsLaw hε hε1 hg lam hs hle h hG sG).1
  have hfin : IsFiniteMeasure μ := ((integrable_const_iff (c := (1 : ℝ))).1 (hint measurable_const (Small.const 1))).resolve_left one_ne_zero
  have i4 : Integrable (fun k => (F k - m) ^ 4) μ := hint (hφ.pow_const 4) (sφ.pow 4)
  refine ⟨i4, ?_⟩
  set Q := 3 * ∫ t in Ioo s R, q t with hQ
  have hy (r : ℝ) (hr : r ∈ Ioo s R) := sqrt_moment_le (lam := lam) hε hε1 hg hs h hF sF hq hqF hr
  have hQ0 : 0 ≤ Q := (Real.sqrt_nonneg _).trans (hy ((s + R) / 2) ⟨by linarith, by linarith⟩)
  refine Real.sqrt_le_iff.2 ⟨hQ0, ?_⟩
  -- the bound tested against a function with compact support
  have key (a : TorusField N → ℝ) (ca : Continuous a) (ha : HasCompactSupport a) : ∫ k, (4 * a k ^ 3 * (F k - m) - 3 * a k ^ 4) ∂μ ≤ Q ^ 2 := by
    obtain ⟨A, hA⟩ := ha.exists_bound_of_continuous ca
    have sa : Small (univ : Set Unit) fun _ => a := (Small.const A).of_le fun _ _ k => (hA k).trans (le_abs_self A)
    have h3 : HasCompactSupport fun k => a k ^ 3 := ha.comp_left (g := fun x => x ^ 3) (by simp)
    have h4 : HasCompactSupport fun k => 4 * m * a k ^ 3 + 3 * a k ^ 4 := ha.comp_left (g := fun x => 4 * m * x ^ 3 + 3 * x ^ 4) (by simp)
    have t1 := tendsto_test (lam := lam) hε hε1 hg hs hsR h hF sF (ψ := fun k => a k ^ 3) (ca.pow 3) h3
    have t2 := tendsto_test (lam := lam) hε hε1 hg hs hsR h (G := fun _ => 1) measurable_const (Small.const 1) (ψ := fun k => 4 * m * a k ^ 3 + 3 * a k ^ 4) (by fun_prop) h4
    have t := (t1.const_mul 4).sub t2
    have e1 : 4 * (∫ k, a k ^ 3 * F k ∂μ) - ∫ k, (4 * m * a k ^ 3 + 3 * a k ^ 4) * 1 ∂μ = ∫ k, (4 * a k ^ 3 * (F k - m) - 3 * a k ^ 4) ∂μ := by
      have j1 : Integrable (fun k => 4 * (a k ^ 3 * F k)) μ := (hint (G := fun k => a k ^ 3 * F k) (by fun_prop) ((sa.pow 3).mul sF)).const_mul 4
      rw [← integral_const_mul, ← integral_sub j1
        (hint (by fun_prop) ((((Small.const (4 * m)).mul (sa.pow 3)).add ((Small.const 3).mul (sa.pow 4))).mul (Small.const 1)))]
      exact integral_congr_ae (ae_of_all _ fun k => by ring)
    rw [e1] at t
    refine le_of_tendsto t ?_
    filter_upwards [Ioo_mem_nhdsGT hsR] with r hr
    have hGF := good_snd hF sF
    obtain ⟨⟨cf, sf⟩, -⟩ := scale_data (lam := lam) hε hε1 hg hs hr.1 le_rfl hGF
    have mem : r ∈ Icc r r := left_mem_Icc.2 le_rfl
    have hRr : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hr.2.le
    have cft : Continuous (scaleMean N ε g lam s (fun p => F p.2) r) := (contDiff_scaleMean hε hε1 hg hs hr.1 hGF).continuous
    have sft : Small (univ : Set Unit) fun _ => scaleMean N ε g lam s (fun p => F p.2) r := sf.comp (fun _ => r) fun _ _ => mem
    have hintr {G : TorusField N → ℝ} (hG : Measurable G) (sG : Small (univ : Set Unit) fun _ => G) : Integrable G (torusObsLaw N ε g lam r (.ofReal R) h) :=
      (integral_obsLaw hε hε1 hg lam (hs.trans hr.1) hRr h hG sG).1
    have one (k : TorusField N) : scaleMean N ε g lam s (fun _ => 1) r k = 1 := by
      rw [scaleMean_eq hε hε1 hg hs hr.1.le good_one, ratio]
      have hz := tilt_one_pos (b := -lam) hg (cutMatrix N ε lam (.ofReal r)) k
      rw [← denom_eq hε hε1 hg hs hr.1.le] at hz
      exact div_self hz.ne'
    have hsq : ∫ k, (scaleMean N ε g lam s (fun p => F p.2) r k - m) ^ 4 ∂torusObsLaw N ε g lam r (.ofReal R) h ≤ Q ^ 2 := (Real.sqrt_le_left hQ0).1 (hy r hr)
    refine le_trans ?_ hsq
    simp only [one, mul_one]
    have i1 := (hintr ((ca.pow 3).mul cft).measurable ((sa.pow 3).mul sft)).const_mul 4
    have i2 := hintr (G := fun k => 4 * m * a k ^ 3 + 3 * a k ^ 4) (by fun_prop) (((Small.const (4 * m)).mul (sa.pow 3)).add ((Small.const 3).mul (sa.pow 4)))
    rw [← integral_const_mul]
    refine (integral_sub i1 i2).symm.trans_le (integral_mono (i1.sub i2) (hintr ((cft.sub continuous_const).pow 4).measurable ((sft.sub (Small.const m)).pow 4)) fun k => ?_)
    refine le_trans (le_of_eq ?_) (fourth_ge (scaleMean N ε g lam s (fun p => F p.2) r k - m) (a k))
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  -- approximation in `L⁴`
  have hmem : MemLp (fun k => F k - m) (ENNReal.ofReal 4) μ := by
    refine (integrable_norm_rpow_iff hφ.aestronglyMeasurable (by simp) ENNReal.ofReal_ne_top).1 (i4.congr (ae_of_all _ fun k => ?_))
    simp only [Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal zero_le_four, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (Even.pow_abs (by decide) _).symm
  have step (e : ℝ) (he : e ∈ Ioo (0 : ℝ) 1) : (1 - e) * ∫ k, (F k - m) ^ 4 ∂μ ≤ Q ^ 2 + (25 * e + 7 * e ^ 2) := by
    obtain ⟨a, ha, hd, ca, -⟩ := hmem.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) (pow_pos he.1 2)
    obtain ⟨A, hA⟩ := ha.exists_bound_of_continuous ca
    have sa : Small (univ : Set Unit) fun _ => a := (Small.const A).of_le fun _ _ k => (hA k).trans (le_abs_self A)
    have hd' : ∫ k, (F k - m - a k) ^ 4 ∂μ ≤ e ^ 2 := by
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun k => ?_))) hd
      simp only [Real.norm_eq_abs]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (Even.pow_abs (by decide) _).symm
    have i1 : Integrable (fun k => 4 * a k ^ 3 * (F k - m) - 3 * a k ^ 4) μ :=
      hint (by fun_prop) ((((Small.const 4).mul (sa.pow 3)).mul sφ).sub ((Small.const 3).mul (sa.pow 4)))
    have i2 : Integrable (fun k => (25 / e + 7) * (F k - m - a k) ^ 4) μ := (hint ((hφ.sub ca.measurable).pow_const 4) ((sφ.sub sa).pow 4)).const_mul _
    have h1 := integral_mono (i4.const_mul (1 - e)) (i1.add i2) fun k => fourth_le he.1 (F k - m) (a k)
    rw [integral_const_mul, integral_add' i1 i2, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hd' (by have := he.1; positivity : 0 ≤ 25 / e + 7)
    have h3 : (25 / e + 7) * e ^ 2 = 25 * e + 7 * e ^ 2 := by
      have := he.1.ne'
      field_simp
    linarith [key a ca ha]
  have l1 : Tendsto (fun e : ℝ => (1 - e) * ∫ k, (F k - m) ^ 4 ∂μ) (𝓝[>] 0) (𝓝 (∫ k, (F k - m) ^ 4 ∂μ)) := by
    have h : Tendsto (fun e : ℝ => (1 - e) * ∫ k, (F k - m) ^ 4 ∂μ) (𝓝 0) (𝓝 ((1 - 0) * ∫ k, (F k - m) ^ 4 ∂μ)) := (by fun_prop : Continuous fun e : ℝ => (1 - e) * ∫ k, (F k - m) ^ 4 ∂μ).tendsto 0
    rw [sub_zero, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun e : ℝ => Q ^ 2 + (25 * e + 7 * e ^ 2)) (𝓝[>] 0) (𝓝 (Q ^ 2)) := by
    have h : Tendsto (fun e : ℝ => Q ^ 2 + (25 * e + 7 * e ^ 2)) (𝓝 0) (𝓝 (Q ^ 2 + (25 * 0 + 7 * 0 ^ 2))) := (by fun_prop : Continuous fun e : ℝ => Q ^ 2 + (25 * e + 7 * e ^ 2)).tendsto 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto l1 l2 (by filter_upwards [Ioo_mem_nhdsGT one_pos] with e he using step e he)

end Phi44Eps.Proofs
