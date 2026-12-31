module

import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Common.Autocorrelation
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.GaussianImages
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.WeakClosure
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.QuantileConvex
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Maps.CameronMartin
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Maxima of logarithmic masses

Lemma 8.2, Steps 1 and 2. The finite Gaussian projections use the exponential correction
`-½⟨f_X, e_j⟩²` of the conditional weight in Step 2. Their weights converge in product (L^1) by
equality of the first moments, so the laws of the maxima converge weakly. We use a Cameron–Martin
shift along a positive test to give every strict lower sublevel positive probability. Ehrhard weak
closure then gives a finite concave score, and the monotone convex Gaussian quantile transport
gives the median inequality by Jensen's inequality.

The Ehrhard image theorem, weak closure and quantile transport are adapted from the corresponding
theorems in https://github.com/scottnarmstrong/Critical2DKPZ.
-/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

namespace KPZ

private theorem tailsMax_mass_facts
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {W : Ω → A → ℝ≥0∞} (hw : Measurable (Function.uncurry W))
    (hpos : ∀ ω x, 0 < W ω x) (hmean : ∀ x, (∫⁻ ω, W ω x ∂P) = 1) :
    Measurable (fun ω => ∫⁻ x, W ω x ∂μ) ∧
      (∀ ω, 0 < ∫⁻ x, W ω x ∂μ) ∧ (∫⁻ ω, ∫⁻ x, W ω x ∂μ ∂P) = 1 := by
  refine ⟨hw.lintegral_prod_right, fun ω => ?_, ?_⟩
  · exact KPZ.Foundations.pos_lintegral μ (hw.comp (measurable_const.prodMk measurable_id)) (hpos ω)
  · rw [lintegral_lintegral_swap (f := W) hw.aemeasurable]
    calc
      (∫⁻ x, ∫⁻ ω, W ω x ∂P ∂μ) = ∫⁻ _ : A, (1 : ℝ≥0∞) ∂μ := lintegral_congr hmean
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

private theorem tailsMax_integrable_log
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {g : Ω → A → ℝ} (hg : Measurable (Function.uncurry g))
    (hi : Integrable (Function.uncurry g) (P.prod μ))
    (hmean : ∀ x, (∫⁻ ω, ENNReal.ofReal (Real.exp (g ω x)) ∂P) = 1) :
    Integrable (fun ω => Real.log (∫⁻ x, ENNReal.ofReal (Real.exp (g ω x)) ∂μ).toReal) P := by
  let M (ω : Ω) := ∫⁻ x, ENNReal.ofReal (Real.exp (g ω x)) ∂μ
  have hw : Measurable (Function.uncurry (fun ω x => ENNReal.ofReal (Real.exp (g ω x)))) :=
    ENNReal.measurable_ofReal.comp hg.exp
  obtain ⟨hm, hp, hM⟩ := tailsMax_mass_facts (P := P) (μ := μ) hw
    (fun ω x => ENNReal.ofReal_pos.2 (Real.exp_pos (g ω x))) hmean
  have hfin : ∀ᵐ ω ∂P, M ω ≠ ⊤ :=
    (ae_lt_top hm (by rw [hM]; exact ENNReal.one_ne_top)).mono fun _ h => h.ne
  have hMi : Integrable (fun ω => (M ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [hM]; exact ENNReal.one_ne_top)
  refine (hMi.add hi.integral_prod_left.abs).mono'
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hm)).aestronglyMeasurable ?_
  filter_upwards [hfin, hi.prod_right_ae] with ω hω hgi
  have hMt : 0 < (M ω).toReal := ENNReal.toReal_pos (hp ω).ne' hω
  have hwi : Integrable (fun x => Real.exp (g ω x)) μ := by
    have hh := integrable_toReal_of_lintegral_ne_top
      (μ := μ) ((hw.comp (measurable_const.prodMk measurable_id)).aemeasurable) hω
    simpa only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, ENNReal.toReal_ofReal
      (Real.exp_pos _).le] using hh
  have he : (∫ x, Real.exp (g ω x) ∂μ) = (M ω).toReal := by
    dsimp only [M]
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall
      fun x => (Real.exp_pos (g ω x)).le), ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => (Real.exp_pos (g ω x)).le
  have hj : Real.exp (∫ x, g ω x ∂μ) ≤ (M ω).toReal := he ▸
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hgi hwi
  have hl : (∫ x, g ω x ∂μ) ≤ Real.log (M ω).toReal := (Real.le_log_iff_exp_le hMt).2 hj
  change ‖Real.log (M ω).toReal‖ ≤ (M ω).toReal + |∫ x, g ω x ∂μ|
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith only [hl, neg_abs_le (∫ x, g ω x ∂μ), hMt.le],
    (Real.log_le_sub_one_of_pos hMt).trans (by linarith only [abs_nonneg (∫ x, g ω x ∂μ)])⟩

/-- Nonnegative densities of equal total mass converge in `L¹` under pointwise convergence. -/
private theorem tailsMax_integral_abs_sub_tendsto
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {w : ℕ → A → ℝ} {wLim : A → ℝ}
    (hi : ∀ n, Integrable (w n) μ) (hiLim : Integrable wLim μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] w n) (hpLim : 0 ≤ᵐ[μ] wLim)
    (hmean : ∀ n, (∫ x, w n x ∂μ) = ∫ x, wLim x ∂μ)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (wLim x))) :
    Tendsto (fun n => ∫ x, |w n x - wLim x| ∂μ) atTop (𝓝 0) := by
  let m (n : ℕ) (x : A) := min (w n x) (wLim x)
  have hm (n : ℕ) : Integrable (m n) μ := (hi n).inf hiLim
  have ht : Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 (∫ x, wLim x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence wLim
      (fun n => (hm n).aestronglyMeasurable) hiLim (fun n => ?_) ?_
    · filter_upwards [hp n, hpLim] with x hx hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hx')]
      exact min_le_right _ _
    · exact hc.mono fun x hx => by simpa only [m, min_self] using hx.min (tendsto_const_nhds (x := wLim x))
  have hid (n : ℕ) : (∫ x, |w n x - wLim x| ∂μ) =
      2 * (∫ x, wLim x ∂μ) - 2 * (∫ x, m n x ∂μ) := by
    rw [show (fun x => |w n x - wLim x|) = fun x => (w n x + wLim x) - 2 * m n x by
      funext x
      change |w n x - wLim x| = w n x + wLim x - 2 * min (w n x) (wLim x)
      rcases le_total (w n x) (wLim x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
        ring,
      integral_sub (show Integrable (fun x => w n x + wLim x) μ from (hi n).add hiLim)
        (show Integrable (fun x => 2 * m n x) μ from (hm n).const_mul 2),
      integral_add (hi n) hiLim, integral_const_mul, hmean]
    ring
  simpa only [hid, sub_self] using (tendsto_const_nhds (x := 2 * ∫ x, wLim x ∂μ)).sub (ht.const_mul (2 : ℝ))

private theorem tailsMax_convex_log_laplace
    {E A : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ]
    {g : E → A → ℝ} (hm : ∀ x, Measurable (g x))
    (hc : ∀ y, ConvexOn ℝ Set.univ (fun x => g x y))
    (hb : ∀ x, ∃ B, ∀ y, g x y ≤ B) :
    ConvexOn ℝ Set.univ
      (fun x => Real.log (∫⁻ y, ENNReal.ofReal (Real.exp (g x y)) ∂μ).toReal) := by
  let M (x : E) := ∫⁻ y, ENNReal.ofReal (Real.exp (g x y)) ∂μ
  have hp (x : E) : 0 < M x :=
    KPZ.Foundations.pos_lintegral μ ((hm x).exp.ennreal_ofReal) fun _ =>
      ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hf (x : E) : M x ≠ ⊤ := by
    obtain ⟨B, hB⟩ := hb x
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp B)) ?_
    calc
      M x ≤ ∫⁻ _ : A, ENNReal.ofReal (Real.exp B) ∂μ :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hB y))
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hpr (x : E) : 0 < (M x).toReal := ENNReal.toReal_pos (hp x).ne' (hf x)
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
  have hab' : 1 - b = a := by linarith only [hab]
  have hbb : b ≤ 1 := by linarith only [ha, hab]
  have h := Foundations.laplaceLogConvex E A μ g hm hc x y b hb' hbb
  change M ((1 - b) • x + b • y) ≤ M x ^ (1 - b) * M y ^ b at h
  rw [hab'] at h
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha (hf x))
      (ENNReal.rpow_ne_top_of_nonneg hb' (hf y))) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
  have hlog := Real.log_le_log (hpr (a • x + b • y)) hto
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpr x) _).ne'
    (Real.rpow_pos_of_pos (hpr y) _).ne', Real.log_rpow (hpr x), Real.log_rpow (hpr y)] at hlog
  exact hlog

private theorem tailsMax_tendsto_mass
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {w : ℕ → Ω × A → ℝ} {wLim : Ω × A → ℝ}
    (hi : ∀ n, Integrable (w n) (P.prod μ)) (hiLim : Integrable wLim (P.prod μ))
    (hp : ∀ n, 0 ≤ᵐ[P.prod μ] w n) (hpLim : 0 ≤ᵐ[P.prod μ] wLim)
    (hmean : ∀ n, (∫ p, w n p ∂P.prod μ) = ∫ p, wLim p ∂P.prod μ)
    (hc : ∀ᵐ p ∂P.prod μ, Tendsto (fun n => w n p) atTop (𝓝 (wLim p))) :
    TendstoInMeasure P (fun n ω => ∫ x, w n (ω, x) ∂μ) atTop
      (fun ω => ∫ x, wLim (ω, x) ∂μ) := by
  have ht := tailsMax_integral_abs_sub_tendsto hi hiLim hp hpLim hmean hc
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hb (n : ℕ) :
      eLpNorm ((fun ω => ∫ x, w n (ω, x) ∂μ) - (fun ω => ∫ x, wLim (ω, x) ∂μ)) 1 P ≤
        ENNReal.ofReal (∫ p, |w n p - wLim p| ∂P.prod μ) := by
    have hni : Integrable (fun p => |w n p - wLim p|) (P.prod μ) :=
      ((hi n).sub hiLim).abs
    rw [eLpNorm_one_eq_lintegral_enorm, integral_prod _ hni,
      ofReal_integral_eq_lintegral_ofReal hni.integral_prod_left
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)]
    refine lintegral_mono_ae ?_
    filter_upwards [(hi n).prod_right_ae, hiLim.prod_right_ae] with ω hn hL
    rw [Pi.sub_apply, ← integral_sub hn hL, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => w n (ω, x) - wLim (ω, x)))
    exact ((hi n).integral_prod_left.sub hiLim.integral_prod_left).aestronglyMeasurable
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
    (fun _ => bot_le) hb

private theorem tailsMax_integrable_wick
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {w : Ω × A → ℝ} (hm : Measurable w) (hp : ∀ p, 0 ≤ w p)
    (hmean : ∀ x, (∫⁻ ω, ENNReal.ofReal (w (ω, x)) ∂P) = 1) :
    Integrable w (P.prod μ) ∧ (∫ p, w p ∂P.prod μ) = 1 := by
  have hw : Measurable (fun p => ENNReal.ofReal (w p)) := hm.ennreal_ofReal
  have hlin : (∫⁻ p, ENNReal.ofReal (w p) ∂P.prod μ) = 1 := by
    rw [lintegral_prod_symm _ hw.aemeasurable]
    calc
      (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (w (ω, x)) ∂P ∂μ) = ∫⁻ _ : A, (1 : ℝ≥0∞) ∂μ :=
        lintegral_congr hmean
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hi : Integrable w (P.prod μ) := by
    have h := integrable_toReal_of_lintegral_ne_top hw.aemeasurable
      (hlin.trans_ne ENNReal.one_ne_top)
    exact h.congr (Filter.Eventually.of_forall fun p => ENNReal.toReal_ofReal (hp p))
  refine ⟨hi, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp)
  rw [hlin, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp) zero_le_one).1 h

private noncomputable def tailsMax_project {l : ℝ≥0∞}
    (e : ℕ → NoiseSpace l) (N : ℕ) (f : NoiseSpace l) : NoiseSpace l :=
  ∑ j : Fin N, ⟪e j, f⟫_ℝ • e j

private noncomputable def tailsMax_exponent {l : ℝ≥0∞}
    (e : ℕ → NoiseSpace l) {N : ℕ} (a : Fin N → ℝ) (f : NoiseSpace l) : ℝ :=
  (∑ j : Fin N, ⟪e j, f⟫_ℝ * a j) - ‖tailsMax_project e N f‖ ^ 2 / 2

private theorem tailsMax_continuous_project {l : ℝ≥0∞} (e : ℕ → NoiseSpace l) (N : ℕ) :
    Continuous (tailsMax_project e N) := by
  unfold tailsMax_project
  refine continuous_finsetSum _ fun j _ => ?_
  have h : Continuous (fun f : NoiseSpace l => ⟪e j, f⟫_ℝ) :=
    continuous_const.inner continuous_id
  exact h.smul (continuous_const (y := e j))

private theorem tailsMax_continuous_exponent {l : ℝ≥0∞} (e : ℕ → NoiseSpace l) {N : ℕ} :
    Continuous (Function.uncurry (tailsMax_exponent e (N := N))) := by
  change Continuous (fun p : (Fin N → ℝ) × NoiseSpace l =>
    (∑ j : Fin N, ⟪e j, p.2⟫_ℝ * p.1 j) - ‖tailsMax_project e N p.2‖ ^ 2 / 2)
  exact (continuous_finsetSum _ fun j _ => (continuous_const.inner continuous_snd).mul
    ((continuous_apply j).comp continuous_fst)).sub
      (((tailsMax_continuous_project e N).comp continuous_snd).norm.pow 2 |>.div_const 2)

private theorem tailsMax_convex_exponent {l : ℝ≥0∞}
    (e : ℕ → NoiseSpace l) {N : ℕ} (f : NoiseSpace l) :
    ConvexOn ℝ Set.univ (fun a : Fin N → ℝ => tailsMax_exponent e a f) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [tailsMax_exponent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    mul_left_comm _ a, mul_left_comm _ b, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination (‖tailsMax_project e N f‖ ^ 2 / 2) * hab

private theorem tailsMax_exponent_bounded {l : ℝ≥0∞}
    (e : ℕ → NoiseSpace l) {N : ℕ} (a : Fin N → ℝ)
    {f : Path → NoiseSpace l} {C : ℝ} (hb : ∀ X, ‖f X‖ ≤ C) :
    ∃ B, ∀ X, tailsMax_exponent e a (f X) ≤ B := by
  refine ⟨∑ j : Fin N, (‖e j‖ * C) * |a j|, fun X => ?_⟩
  unfold tailsMax_exponent
  apply (sub_le_self _ (by positivity)).trans
  apply Finset.sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb X) (norm_nonneg _)))
    (abs_nonneg _)

private theorem tailsMax_ae_eval_project {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (e : ℕ → NoiseSpace l) (N : ℕ) (f : NoiseSpace l) :
    ξ (tailsMax_project e N f) =ᵐ[P] fun ω => ∑ j : Fin N, ⟪e j, f⟫_ℝ * ξ (e j) ω := by
  let U := Foundations.Noise.whiteNoiseToL2 hξ
  have he : U (tailsMax_project e N f) = ∑ j : Fin N, ⟪e j, f⟫_ℝ • U (e j) := by
    simp only [tailsMax_project, map_sum, map_smul]
  refine (Foundations.Noise.whiteNoiseToL2_ae_eval hξ _).symm.trans ?_
  change ⇑(U (tailsMax_project e N f)) =ᵐ[P] _
  rw [he]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hm (j : Fin N) : ⇑(⟪e j, f⟫_ℝ • U (e j)) =ᵐ[P]
      fun ω => ⟪e j, f⟫_ℝ * ξ (e j) ω :=
    (Lp.coeFn_smul ⟪e j, f⟫_ℝ (U (e j))).trans
      ((Foundations.Noise.whiteNoiseToL2_ae_eval hξ (e j)).const_smul _)
  filter_upwards [ae_all_iff.2 hm] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hω j

private noncomputable def tailsMax_wick {l : ℝ≥0∞}
    {Ω : Type} (ξ : NoiseSpace l → Ω → ℝ) (f : NoiseSpace l) (ω : Ω) : ℝ :=
  Real.exp (ξ f ω - ‖f‖ ^ 2 / 2)

private theorem tailsMax_wick_mean {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (f : NoiseSpace l) :
    (∫⁻ ω, ENNReal.ofReal (tailsMax_wick ξ f ω) ∂P) = 1 := by
  have he (ω : Ω) : tailsMax_wick ξ f ω = Real.exp (ξ f ω) * Real.exp (-(‖f‖ ^ 2 / 2)) := by
    rw [tailsMax_wick, ← Real.exp_add, sub_eq_add_neg]
  have hi : Integrable (tailsMax_wick ξ f) P := by
    exact ((hξ.integrable_exp_eval f).mul_const (Real.exp (-(‖f‖ ^ 2 / 2)))).congr
      (ae_of_all _ fun ω => (he ω).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp_rw [he, integral_mul_const, hξ.integral_exp_eval, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

private theorem tailsMax_tendsto_wick {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {e : ℕ → NoiseSpace l}
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) (f : NoiseSpace l) :
    ∀ᵐ ω ∂P, Tendsto (fun N => Real.exp (tailsMax_exponent e (fun j : Fin N => ξ (e j) ω) f))
      atTop (𝓝 (tailsMax_wick ξ f ω)) := by
  have ha := Foundations.Noise.ae_tendsto_seriesPartial_of_hasSum hξ
    (Foundations.Noise.orthogonal_of_orthonormal_nonzero he)
    (Foundations.Noise.hasSum_inner_smul_of_dense he hd f)
  have hp : Tendsto (fun N => tailsMax_project e N f) atTop (𝓝 f) := by
    unfold tailsMax_project
    simp_rw [Fin.sum_univ_eq_sum_range (fun j => ⟪e j, f⟫_ℝ • e j)]
    exact (Foundations.Noise.hasSum_inner_smul_of_dense he hd f).tendsto_sum_nat
  filter_upwards [ha] with ω hω
  unfold tailsMax_exponent tailsMax_wick
  simp_rw [Fin.sum_univ_eq_sum_range (fun j => ⟪e j, f⟫_ℝ * ξ (e j) ω)]
  exact Real.continuous_exp.continuousAt.tendsto.comp (hω.sub ((hp.norm.pow 2).div_const 2))

private noncomputable def tailsMax_projected_weight {l : ℝ≥0∞}
    {Ω : Type} (ξ : NoiseSpace l → Ω → ℝ) (e : ℕ → NoiseSpace l) (f : Path → NoiseSpace l)
    (N : ℕ) (p : Ω × Path) : ℝ :=
  Real.exp (tailsMax_exponent e (fun j : Fin N => ξ (e j) p.1) (f p.2))

private noncomputable def tailsMax_full_weight {l : ℝ≥0∞}
    {Ω : Type} (ξ : NoiseSpace l → Ω → ℝ) (f : Path → NoiseSpace l) (p : Ω × Path) : ℝ :=
  tailsMax_wick ξ (f p.2) p.1

section ProjectionLimit

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) {e : ℕ → NoiseSpace l}
    {f : Path → NoiseSpace l} (hf : Measurable f)

include hξ hf in
private theorem tailsMax_projected_weight_measurable (N : ℕ) :
    Measurable (tailsMax_projected_weight ξ e f N) :=
  ((tailsMax_continuous_exponent e).measurable.comp
    ((Measurable.of_eval fun j : Fin N =>
      (Foundations.Noise.measurable_eval hξ (e j)).comp measurable_fst).prodMk
      (hf.comp measurable_snd))).exp

include hξ hf in
private theorem tailsMax_full_weight_measurable : Measurable (tailsMax_full_weight ξ f) :=
  (hξ.measurable_uncurry.comp ((hf.comp measurable_snd).prodMk measurable_fst) |>.sub
    (((hf.comp measurable_snd).norm.pow_const 2).div_const 2)).exp

include hξ in
private theorem tailsMax_projected_weight_mean (N : ℕ) (X : Path) :
    (∫⁻ ω, ENNReal.ofReal (tailsMax_projected_weight ξ e f N (ω, X)) ∂P) = 1 := by
  refine (lintegral_congr_ae ?_).trans (tailsMax_wick_mean hξ (tailsMax_project e N (f X)))
  filter_upwards [tailsMax_ae_eval_project hξ e N (f X)] with ω hω
  simp only [tailsMax_projected_weight, tailsMax_exponent, tailsMax_wick, hω]

include hξ hf in
private theorem tailsMax_ae_projected_weights [IsProbabilityMeasure P]
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂P.prod μ, Tendsto (fun N => tailsMax_projected_weight ξ e f N p) atTop
      (𝓝 (tailsMax_full_weight ξ f p)) := by
  have hs := measurableSet_tendsto_fun (l := (atTop : Filter ℕ))
    (tailsMax_projected_weight_measurable hξ (e := e) hf) (tailsMax_full_weight_measurable hξ hf)
  apply (Measure.ae_prod_iff_ae_ae hs).2
  exact (Measure.ae_ae_comm hs).2 (ae_of_all _ fun X => tailsMax_tendsto_wick hξ he hd (f X))

include hξ hf in
private theorem tailsMax_tendsto_projected_mass [IsProbabilityMeasure P]
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    TendstoInMeasure P (fun N ω => ∫ X, tailsMax_projected_weight ξ e f N (ω, X) ∂μ)
      atTop (fun ω => ∫ X, tailsMax_full_weight ξ f (ω, X) ∂μ) := by
  have hLim := tailsMax_integrable_wick (P := P) (μ := μ) (tailsMax_full_weight_measurable hξ hf)
    (fun p => (Real.exp_pos _).le) (fun X => tailsMax_wick_mean hξ (f X))
  have hN (N : ℕ) := tailsMax_integrable_wick (P := P) (μ := μ)
    (tailsMax_projected_weight_measurable hξ (e := e) hf N)
    (fun p => (Real.exp_pos _).le) (tailsMax_projected_weight_mean (e := e) (f := f) hξ N)
  exact tailsMax_tendsto_mass (fun N => (hN N).1) hLim.1
    (fun N => ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (fun N => (hN N).2.trans hLim.2.symm) (tailsMax_ae_projected_weights hξ hf he hd μ)

include hξ hf in
private theorem tailsMax_tendsto_lintegral_mass [IsProbabilityMeasure P]
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    TendstoInMeasure P
      (fun N ω => (∫⁻ X, ENNReal.ofReal (tailsMax_projected_weight ξ e f N (ω, X)) ∂μ).toReal)
      atTop (fun ω => (∫⁻ X, ENNReal.ofReal (tailsMax_full_weight ξ f (ω, X)) ∂μ).toReal) := by
  have heq {w : Ω × Path → ℝ} (hi : Integrable w (P.prod μ)) (hp : ∀ p, 0 ≤ w p) :
      (fun ω => ∫ X, w (ω, X) ∂μ) =ᵐ[P]
      fun ω => (∫⁻ X, ENNReal.ofReal (w (ω, X)) ∂μ).toReal := by
    filter_upwards [hi.prod_right_ae] with ω hω
    rw [← ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun X => hp (ω, X)),
      ENNReal.toReal_ofReal (integral_nonneg fun X => hp (ω, X))]
  have hLim := tailsMax_integrable_wick (P := P) (μ := μ) (tailsMax_full_weight_measurable hξ hf)
    (fun p => (Real.exp_pos _).le) (fun X => tailsMax_wick_mean hξ (f X))
  have hN (N : ℕ) := tailsMax_integrable_wick (P := P) (μ := μ)
    (tailsMax_projected_weight_measurable hξ (e := e) hf N)
    (fun p => (Real.exp_pos _).le) (tailsMax_projected_weight_mean (e := e) (f := f) hξ N)
  exact ((tailsMax_tendsto_projected_mass hξ hf he hd μ).congr_left
    (fun N => heq (hN N).1 (fun _ => (Real.exp_pos _).le))).congr_right
      (heq hLim.1 (fun _ => (Real.exp_pos _).le))

end ProjectionLimit

private theorem tailsMax_tendsto_pi
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : ℕ → Ω → ι → ℝ} {g : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun N ω => f N ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hsum : Tendsto (fun N => ∑ i, P {ω | ε ≤ dist (f N ω i) (g ω i)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (tendstoInMeasure_iff_dist.1 (h i)) ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
  intro N
  refine (measure_mono (t := ⋃ i, {ω | ε ≤ dist (f N ω i) (g ω i)}) ?_).trans
    (measure_iUnion_fintype_le P _)
  intro ω hω
  have he : ¬ dist (f N ω) (g ω) < ε := not_lt.2 hω
  rw [dist_pi_lt_iff hε, not_forall] at he
  obtain ⟨i, hi⟩ := he
  exact Set.mem_iUnion.2 ⟨i, not_lt.1 hi⟩

private theorem tailsMax_ciSup_eq_finset_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) :
    (⨆ i, u i) = Finset.univ.sup' Finset.univ_nonempty u := by
  apply le_antisymm
  · exact ciSup_le fun i => Finset.le_sup' u (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ => le_ciSup (Set.finite_range u).bddAbove i

private theorem tailsMax_continuous_ciSup {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (fun u : ι → ℝ => ⨆ i, u i) := by
  simp_rw [tailsMax_ciSup_eq_finset_sup]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => continuous_apply i

private theorem tailsMax_convex_ciSup {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x => ⨆ i, f i x) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ciSup_le fun i => ?_⟩
  have hl (z : E) : f i z ≤ ⨆ j, f j z := le_ciSup (Set.finite_range (fun j => f j z)).bddAbove i
  exact ((hf i).2 hx hy ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hl x) ha) (mul_le_mul_of_nonneg_left (hl y) hb))

private noncomputable def tailsMax_F {l : ℝ≥0∞} {ι : Type}
    (e : ℕ → NoiseSpace l) (f : ι → Path → NoiseSpace l) (μ : ι → Measure Path)
    (α : ι → ℝ) {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  ⨆ i, Real.log (∫⁻ X, ENNReal.ofReal (Real.exp (tailsMax_exponent e a (f i X))) ∂μ i).toReal + α i

private noncomputable def tailsMax_V {l : ℝ≥0∞} {ι Ω : Type}
    (ξ : NoiseSpace l → Ω → ℝ) (f : ι → Path → NoiseSpace l) (μ : ι → Measure Path)
    (α : ι → ℝ) (ω : Ω) : ℝ :=
  ⨆ i, Real.log (∫⁻ X, ENNReal.ofReal (tailsMax_full_weight ξ (f i) (ω, X)) ∂μ i).toReal + α i

section FiniteFamilies

variable {l : ℝ≥0∞} {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {e : ℕ → NoiseSpace l}
    {f : ι → Path → NoiseSpace l} (hf : ∀ i, Measurable (f i))
    {μ : ι → Measure Path} (hμ : ∀ i, IsProbabilityMeasure (μ i)) (α : ι → ℝ)
    (hb : ∀ i, ∃ C, ∀ X, ‖f i X‖ ≤ C)

include hf hμ hb in
private theorem tailsMax_convex_F (N : ℕ) : ConvexOn ℝ Set.univ (tailsMax_F e f μ α (N := N)) := by
  apply tailsMax_convex_ciSup
  intro i
  let := hμ i
  obtain ⟨C, hC⟩ := hb i
  exact (tailsMax_convex_log_laplace (μ := μ i)
      (fun a => (tailsMax_continuous_exponent e).measurable.comp
        (measurable_const.prodMk (hf i)))
      (fun X => tailsMax_convex_exponent e (f i X))
      (fun a => tailsMax_exponent_bounded e a hC)).add (convexOn_const (α i) convex_univ)

omit [IsProbabilityMeasure P] in
include hξ hf hμ in
private theorem tailsMax_measurable_V : Measurable (tailsMax_V ξ f μ α) := by
  apply tailsMax_continuous_ciSup.measurable.comp
  apply Measurable.of_eval
  intro i
  let := hμ i
  have hw : Measurable (Function.uncurry
      (fun ω X => ENNReal.ofReal (tailsMax_full_weight ξ (f i) (ω, X)))) :=
    (tailsMax_full_weight_measurable hξ (hf i)).ennreal_ofReal
  exact (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    hw.lintegral_prod_right)).add_const (α i)

include hξ hf hμ hb in
private theorem tailsMax_V_distribution_limit
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) :
    TendstoInDistribution (fun N ω => tailsMax_F e f μ α (fun j : Fin N => ξ (e j) ω))
      atTop (tailsMax_V ξ f μ α) (fun _ => P) P := by
  let M (ω : Ω) (i : ι) := (∫⁻ X, ENNReal.ofReal (tailsMax_full_weight ξ (f i) (ω, X)) ∂μ i).toReal
  let Mseq (N : ℕ) (ω : Ω) (i : ι) :=
    (∫⁻ X, ENNReal.ofReal (tailsMax_projected_weight ξ e (f i) N (ω, X)) ∂μ i).toReal
  have ht : TendstoInMeasure P Mseq atTop M :=
    tailsMax_tendsto_pi fun i =>
      let := hμ i
      tailsMax_tendsto_lintegral_mass hξ (hf i) he hd (μ i)
  have hp (i : ι) : ∀ᵐ ω ∂P, 0 < M ω i := by
    let := hμ i
    have hw : Measurable (Function.uncurry
        (fun ω X => ENNReal.ofReal (tailsMax_full_weight ξ (f i) (ω, X)))) :=
      (tailsMax_full_weight_measurable hξ (hf i)).ennreal_ofReal
    obtain ⟨hm, hp, hn⟩ := tailsMax_mass_facts (P := P) (μ := μ i) hw
      (fun _ _ => ENNReal.ofReal_pos.2 (Real.exp_pos _)) (fun X => tailsMax_wick_mean hξ (f i X))
    filter_upwards [ae_lt_top hm (by rw [hn]; exact ENNReal.one_ne_top)] with ω hω
    exact ENNReal.toReal_pos (hp ω).ne' hω.ne
  have hmeas (N : ℕ) : Measurable (fun ω => tailsMax_F e f μ α (fun j : Fin N => ξ (e j) ω)) :=
    (continuousOn_univ.mp ((tailsMax_convex_F (e := e) hf hμ α hb N).continuousOn
      isOpen_univ)).measurable.comp (Measurable.of_eval fun j : Fin N =>
        Foundations.Noise.measurable_eval hξ (e j))
  refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable ?_
    (fun N => (hmeas N).aemeasurable) (tailsMax_measurable_V hξ hf hμ α).aemeasurable
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N => (hmeas N).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨sub, hsub, hlim⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub, hsub, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hp] with ω hω hpω
  have hlogs : Tendsto (fun k i => Real.log (Mseq (ns (sub k)) ω i) + α i) atTop
      (𝓝 (fun i => Real.log (M ω i) + α i)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact ((Real.continuousAt_log (hpω i).ne').tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hω)).add_const (α i)
  exact tailsMax_continuous_ciSup.continuousAt.tendsto.comp hlogs

include hξ hf hμ hb in
private theorem tailsMax_law_ehrhard
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) :
    Ehrhard.IsEhrhardType (P.map (tailsMax_V ξ f μ α)) := by
  have ht := tailsMax_V_distribution_limit hξ hf hμ α hb he hd
  apply Ehrhard.EhrhardType.isEhrhardType_of_tendsto _ _ ht.tendsto
  intro N
  let S : Finset (Fin N) := Finset.univ
  let D : (S → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ)
        (⟨j, Finset.mem_univ _⟩ : S))
  let Y (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun j => ξ (e j) ω)
  have hy : HasGaussianLaw Y P := by
    have hh := (hξ.isGaussianProcess.comp_right (fun j : Fin N => e j)).hasGaussianLaw S
    exact HasGaussianLaw.map hh D
  let G := tailsMax_F e f μ α (N := N) ∘ EuclideanSpace.equiv (Fin N) ℝ
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
    simpa only [G, Function.comp_apply, map_add, map_smul] using
      (tailsMax_convex_F (e := e) hf hμ α hb N).2
        (Set.mem_univ (EuclideanSpace.equiv (Fin N) ℝ x))
        (Set.mem_univ (EuclideanSpace.equiv (Fin N) ℝ y)) ha hb' hab
  have := hy.isGaussian_map
  have h := Ehrhard.EhrhardType.isEhrhardType_map_of_convex (P.map Y) G hG
  rw [AEMeasurable.map_map_of_aemeasurable
    (continuousOn_univ.mp (hG.continuousOn isOpen_univ)).measurable.aemeasurable hy.aemeasurable] at h
  exact h

include hξ hf hμ hb in
private theorem tailsMax_V_same_law {P' : Measure Ω} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace l → Ω → ℝ} (hξ' : IsWhiteNoise l ξ' P')
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) :
    P.map (tailsMax_V ξ f μ α) = P'.map (tailsMax_V ξ' f μ α) := by
  have ht := tailsMax_V_distribution_limit hξ hf hμ α hb he hd
  have ht' := tailsMax_V_distribution_limit hξ' hf hμ α hb he hd
  have hnoise := Foundations.noiseLaw l Ω P ξ hξ Ω P' ξ' hξ'
  have hterm (N : ℕ) :
      P.map (fun ω => tailsMax_F e f μ α (fun j : Fin N => ξ (e j) ω)) =
        P'.map (fun ω => tailsMax_F e f μ α (fun j : Fin N => ξ' (e j) ω)) := by
    let H (z : NoiseSpace l → ℝ) := tailsMax_F e f μ α (fun j : Fin N => z (e j))
    have hm : Measurable H :=
      (continuousOn_univ.mp ((tailsMax_convex_F (e := e) hf hμ α hb N).continuousOn
        isOpen_univ)).measurable.comp (Measurable.of_eval fun j : Fin N => measurable_pi_apply (e j))
    have hme (ζ : NoiseSpace l → Ω → ℝ) (hζ : Measurable (Function.uncurry ζ)) :
        Measurable (fun ω h => ζ h ω) :=
      Measurable.of_eval fun h => hζ.comp (measurable_const.prodMk measurable_id)
    exact (Measure.map_map hm (hme ξ hξ.measurable_uncurry)).symm.trans
      ((congrArg (Measure.map H) hnoise).trans (Measure.map_map hm (hme ξ' hξ'.measurable_uncurry)))
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ))
    (tendsto_nhds_unique ht.tendsto (ht'.tendsto.congr fun N => Subtype.ext (hterm N).symm))

end FiniteFamilies

private theorem tailsMax_exists_positive_Lp
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ] :
    ∃ h : Lp ℝ 2 μ, ∀ᵐ a ∂μ, 0 < h a := by
  obtain ⟨ν, hν, hμν, hνμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let g (a : A) := Real.sqrt (ν.rnDeriv μ a).toReal
  have hm := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv ν μ)
  have hg : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq hm.sqrt.aestronglyMeasurable).2
    simpa only [g, Function.comp_apply, Real.sq_sqrt ENNReal.toReal_nonneg] using
      integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν μ).aemeasurable
        (Measure.lintegral_rnDeriv_lt_top ν μ).ne
  refine ⟨hg.toLp g, ?_⟩
  filter_upwards [hg.coeFn_toLp, Measure.rnDeriv_pos' hμν, Measure.rnDeriv_ne_top ν μ] with a ha hp ht
  rw [ha]
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hp.ne' ht)

private theorem tailsMax_inner_positive
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {h k : Lp ℝ 2 μ}
    (hh : ∀ᵐ a ∂μ, 0 < h a) (hk : ∀ᵐ a ∂μ, 0 ≤ k a) (hne : k ≠ 0) :
    0 < ⟪h, k⟫_ℝ := by
  rw [L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℝ) h k
  have hp : ∀ᵐ a ∂μ, 0 ≤ ⟪h a, k a⟫_ℝ := by
    filter_upwards [hh, hk] with a ha hka
    exact mul_nonneg hka ha.le
  rw [integral_pos_iff_support_of_nonneg_ae hp hi]
  apply pos_iff_ne_zero.mpr
  intro hz
  have hz' : ∀ᵐ a ∂μ, ⟪h a, k a⟫_ℝ = 0 := ae_iff.2 hz
  apply hne (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
  filter_upwards [hh, hz'] with a ha hva
  exact (mul_eq_zero.mp hva).resolve_right ha.ne'

private theorem tailsMax_profile_norm_sq (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X : Path) :
    ‖pathProfile η d v l J X‖ ^ 2 = pairPotential η d v 0 * (volume J).toReal := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  rw [← real_inner_self_eq_norm_sq, Foundations.Profile.inner_profile η hd hv hl hJ hJf hJ hJf]
  simp only [Set.inter_self, sub_self, setIntegral_const, smul_eq_mul, measureReal_def,
    periodize_pairPotential_zero η v hd hdl, mul_comm]

private theorem tailsMax_profile_nonneg (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, 0 ≤ pathProfile η d v l J X p := by
  have hm := (Foundations.pathProfile η d v l hd hv hl J hJ hJf).1 X
  unfold pathProfile
  rw [dite_eq_left hm]
  filter_upwards [hm.coeFn_toLp] with p hp
  rw [hp]
  unfold pathProfileFun
  apply mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1))
  exact tsum_nonneg fun _ => mul_nonneg (inv_nonneg.2 (sq_nonneg d)) (η.nonneg _)

/-- Negative shifts in a strictly positive direction send each mass to zero. -/
private theorem tailsMax_shifted_mass_vanishes
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {f : Path → NoiseSpace l} (hf : Measurable f) (μ : Measure Path) [IsProbabilityMeasure μ]
    {h : NoiseSpace l} (hh : ∀ X, 0 < ⟪h, f X⟫_ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫⁻ X, ENNReal.ofReal
      (tailsMax_full_weight (shiftNoise ξ (-(n : ℝ) • h)) f (ω, X)) ∂μ) atTop (𝓝 0) := by
  let W (ζ : NoiseSpace l → Ω → ℝ) (ω : Ω) (X : Path) :=
    ENNReal.ofReal (tailsMax_full_weight ζ f (ω, X))
  have hm (r : NoiseSpace l) : Measurable (Function.uncurry (W (shiftNoise ξ r))) :=
    (tailsMax_full_weight_measurable (Maps.isWhiteNoise_shift hξ r) hf).ennreal_ofReal
  have hw : Measurable (Function.uncurry (W ξ)) :=
    (tailsMax_full_weight_measurable hξ hf).ennreal_ofReal
  obtain ⟨hM, _, hmean⟩ := tailsMax_mass_facts (P := P) (μ := μ) hw
    (fun _ _ => ENNReal.ofReal_pos.2 (Real.exp_pos _)) (fun X => tailsMax_wick_mean hξ (f X))
  filter_upwards [ae_lt_top hM (by rw [hmean]; exact ENNReal.one_ne_top)] with ω hω
  have he (n : ℕ) (X : Path) : W (shiftNoise ξ (-(n : ℝ) • h)) ω X =
      W ξ ω X * ENNReal.ofReal (Real.exp (-(n : ℝ) * ⟪h, f X⟫_ℝ)) := by
    simp only [W, tailsMax_full_weight, tailsMax_wick, shiftNoise, real_inner_smul_left]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hc : ∀ᵐ X ∂μ, Tendsto (fun n : ℕ => W (shiftNoise ξ (-(n : ℝ) • h)) ω X)
      atTop (𝓝 0) := ae_of_all _ fun X => by
    simp_rw [he]
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hh X)
    have hex := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
    have hfin : W ξ ω X ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [ENNReal.ofReal_zero, mul_zero, neg_mul, Function.comp_apply] using
      ENNReal.Tendsto.const_mul hex (Or.inr hfin)
  have hslice (n : ℕ) : Measurable (W (shiftNoise ξ (-(n : ℝ) • h)) ω) :=
    (hm (-(n : ℝ) • h)).comp (measurable_const.prodMk measurable_id)
  have ht := tendsto_lintegral_of_dominated_convergence (W ξ ω) hslice
    (fun n => ae_of_all _ fun X => by
      rw [he]
      refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg n)) (hh X).le)
    hω.ne hc
  simpa only [W, lintegral_zero] using ht

private theorem tailsMax_lower_support
    {l : ℝ≥0∞} {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {e : ℕ → NoiseSpace l}
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    {f : ι → Path → NoiseSpace l} (hf : ∀ i, Measurable (f i))
    {μ : ι → Measure Path} (hμ : ∀ i, IsProbabilityMeasure (μ i)) (α : ι → ℝ)
    (hb : ∀ i, ∃ C, ∀ X, ‖f i X‖ ≤ C)
    {h : NoiseSpace l} (hh : ∀ i X, 0 < ⟪h, f i X⟫_ℝ) (z : ℝ) :
    0 < P {ω | tailsMax_V ξ f μ α ω < z} := by
  by_contra! hzero
  have hz := nonpos_iff_eq_zero.1 hzero
  have hlarge (n : ℕ) : ∀ᵐ ω ∂P,
      ¬ tailsMax_V (shiftNoise ξ (-(n : ℝ) • h)) f μ α ω < z := by
    let r : NoiseSpace l := -(n : ℝ) • h
    let Q := Maps.cmMeasure ξ P r
    have hQ : IsWhiteNoise l (shiftNoise ξ r) Q := Maps.isWhiteNoise_shift hξ r
    let := hQ.isGaussianProcess.isProbabilityMeasure
    have hl := tailsMax_V_same_law hξ hf hμ α hb hQ he hd
    have hv : Measurable (tailsMax_V ξ f μ α) := tailsMax_measurable_V hξ hf hμ α
    have hv' : Measurable (tailsMax_V (shiftNoise ξ r) f μ α) :=
      tailsMax_measurable_V hQ hf hμ α
    have hz' : Q {ω | tailsMax_V (shiftNoise ξ r) f μ α ω < z} = 0 := by
      have hs := congrArg (fun ν : Measure ℝ => ν (Set.Iio z)) hl
      rw [Measure.map_apply hv measurableSet_Iio, Measure.map_apply hv' measurableSet_Iio] at hs
      exact hs.symm.trans hz
    have ha : ∀ᵐ ω ∂Q, ¬ tailsMax_V (shiftNoise ξ r) f μ α ω < z :=
      ae_iff.2 (by simpa only [not_not] using hz')
    have hm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-ξ r ω - ‖r‖ ^ 2 / 2))) :=
      ((Foundations.Noise.measurable_eval hξ r).neg.sub_const _).exp.ennreal_ofReal
    exact ((ae_withDensity_iff hm).1 ha).mono fun ω hω =>
      hω (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsmall (i : ι) := by
    let := hμ i
    exact tailsMax_shifted_mass_vanishes hξ (hf i) (μ i) (hh i)
  have hwpos (i : ι) (n : ℕ) (ω : Ω) : 0 < ∫⁻ X, ENNReal.ofReal
      (tailsMax_full_weight (shiftNoise ξ (-(n : ℝ) • h)) (f i) (ω, X)) ∂μ i := by
    let := hμ i
    have hm := tailsMax_full_weight_measurable (Maps.isWhiteNoise_shift hξ (-(n : ℝ) • h)) (hf i)
    exact KPZ.Foundations.pos_lintegral (μ i) ((hm.comp (measurable_const.prodMk
      measurable_id)).ennreal_ofReal)
      fun _ => ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have habs : ∀ᵐ ω ∂P, False := by
    filter_upwards [ae_all_iff.2 hlarge, ae_all_iff.2 hsmall] with ω ho hlim
    have hzlim (i : ι) : ∀ᶠ n : ℕ in atTop, (∫⁻ X, ENNReal.ofReal
        (tailsMax_full_weight (shiftNoise ξ (-(n : ℝ) • h)) (f i) (ω, X)) ∂μ i) <
        ENNReal.ofReal (Real.exp (z - α i)) :=
      (hlim i).eventually_lt_const (ENNReal.ofReal_pos.2 (Real.exp_pos _))
    obtain ⟨n, hn⟩ := (eventually_all.2 hzlim).exists
    apply ho n
    rw [tailsMax_V, tailsMax_ciSup_eq_finset_sup, Finset.sup'_lt_iff]
    intro i _
    have hi := hn i
    have hfin := hi.trans (ENNReal.ofReal_lt_top)
    have hto := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).2 hi
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have hlog := Real.log_lt_log (ENNReal.toReal_pos (hwpos i n ω).ne' hfin.ne) hto
    rw [Real.log_exp] at hlog
    exact lt_sub_iff_add_lt.mp hlog
  exact (IsProbabilityMeasure.ne_zero P) (by simpa using habs)

private theorem tailsMax_gaussian_half :
    (1 / 2 : ℝ≥0∞) ≤ (gaussianReal 0 1) (Set.Iic 0) := by
  let G := gaussianReal 0 1
  have he : G (Set.Ioi 0) = G (Set.Iio 0) := by
    have hm : G.map (fun x : ℝ => -x) = G := by
      simpa only [G, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
    have h := congrArg (fun ν : Measure ℝ => ν (Set.Iio 0)) hm
    rw [Measure.map_apply (continuous_neg.measurable) measurableSet_Iio] at h
    simpa only [Set.preimage_ofPred_eq, Set.Iio, Set.Ioi, neg_lt_zero] using h
  have hle : G (Set.Ioi 0) ≤ G (Set.Iic 0) :=
    he.trans_le (measure_mono (Set.Iio_subset_Iic le_rfl))
  have hs : G (Set.Iic 0) + G (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have h : (1 : ℝ≥0∞) ≤ G (Set.Iic 0) * 2 := by
    rw [mul_two, ← hs]
    exact add_le_add_right hle _
  exact ENNReal.div_le_of_le_mul h

/-- A finite Ehrhard score extends to the closed CDF, and Jensen bounds the median. -/
private theorem tailsMax_ehrhard_conclusion
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hm : Measurable V) (hi : Integrable V P)
    (hE : Ehrhard.IsEhrhardType (P.map V)) (hp : ∀ a, 0 < P {ω | V ω < a}) :
    (1 / 2 : ℝ≥0∞) ≤ P {ω | V ω ≤ ∫ ω', V ω' ∂P} ∧
      ∃ g : ℝ → ℝ, ConcaveOn ℝ Set.univ g ∧
        ∀ z, (P {ω | V ω ≤ z}).toReal = cdf (gaussianReal 0 1) (g z) := by
  let ν := P.map V
  let := hE.1
  let Q := Ehrhard.EhrhardType.gaussianQuantileTransport ν
  have hQ := Ehrhard.EhrhardType.convexOn_gaussianQuantileTransport hE
  have hQc : Continuous Q := continuousOn_univ.mp (hQ.continuousOn isOpen_univ)
  have hQm := Ehrhard.EhrhardType.monotone_gaussianQuantileTransport ν
  have hmap := Ehrhard.EhrhardType.map_gaussianQuantileTransport ν
  have hVi : Integrable id ν :=
    (integrable_map_measure continuous_id.measurable.aestronglyMeasurable hm.aemeasurable).2 hi
  have hQi : Integrable Q (gaussianReal 0 1) :=
    (integrable_map_measure continuous_id.measurable.aestronglyMeasurable hQc.measurable.aemeasurable).1
      (hmap.symm ▸ hVi)
  have hmean : (∫ x, Q x ∂gaussianReal 0 1) = ∫ ω, V ω ∂P := by
    calc
      _ = ∫ x, id x ∂(gaussianReal 0 1).map Q :=
        (integral_map hQc.measurable.aemeasurable continuous_id.measurable.aestronglyMeasurable).symm
      _ = ∫ x, id x ∂ν := by rw [show (gaussianReal 0 1).map Q = ν from hmap]
      _ = _ := integral_map hm.aemeasurable continuous_id.measurable.aestronglyMeasurable
  have hj : Q 0 ≤ ∫ ω, V ω ∂P := by
    have hiG : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hJ := hQ.map_integral_le hQc.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hiG hQi
    rw [integral_id_gaussianReal] at hJ
    exact hJ.trans_eq hmean
  have hdown (z : ℝ) : ν (Set.Iic z) = P {ω | V ω ≤ z} :=
    Measure.map_apply hm measurableSet_Iic
  refine ⟨?_, ?_⟩
  · rw [← hdown, ← hmap, Measure.map_apply hQc.measurable measurableSet_Iic]
    exact tailsMax_gaussian_half.trans (measure_mono fun x hx => (hQm hx).trans hj)
  have hpos (z : ℝ) : 0 < ν (Set.Iio z) := by
    rw [show ν (Set.Iio z) = P {ω | V ω < z} from Measure.map_apply hm measurableSet_Iio]
    exact hp z
  rcases hE.2 with ⟨c, hc⟩ | ⟨_, g, hg, he⟩
  · have h := hpos c
    change 0 < P.map V (Set.Iio c) at h
    rw [hc, Measure.dirac_apply' _ measurableSet_Iio] at h
    simp at h
  have hset : {z | 0 < ν (Set.Iio z)} = Set.univ :=
    Set.eq_univ_of_forall hpos
  have hg' : ConcaveOn ℝ Set.univ g := hset ▸ hg
  have hC : Continuous (fun z => cdf (gaussianReal 0 1) (g z)) :=
    Ehrhard.EhrhardType.continuous_standardGaussian_cdf.comp
      (continuousOn_univ.mp (hg'.continuousOn isOpen_univ))
  refine ⟨g, hg', fun z => ?_⟩
  rw [← hdown]
  refine le_antisymm ?_ ((he z (hpos z)) ▸ measureReal_mono Set.Iio_subset_Iic_self)
  let a (n : ℕ) := z + 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 z) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add z
  apply ge_of_tendsto (hC.continuousAt.tendsto.comp ha)
  exact Eventually.of_forall fun n => by
    change (ν (Set.Iic z)).toReal ≤ cdf (gaussianReal 0 1) (g (a n))
    rw [← he (a n) (hpos (a n))]
    exact measureReal_mono (Set.Iic_subset_Iio.2 (lt_add_of_pos_right _ (by positivity)))

private theorem tailsMax_integrable_exponent
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {f : Path → NoiseSpace l} (hf : Measurable f) {C : ℝ} (hb : ∀ X, ‖f X‖ ≤ C)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    Integrable (fun p : Ω × Path => ξ (f p.2) p.1 - ‖f p.2‖ ^ 2 / 2) (P.prod μ) := by
  let g (p : Ω × Path) := ξ (f p.2) p.1
  have hm : Measurable g :=
    hξ.measurable_uncurry.comp ((hf.comp measurable_snd).prodMk measurable_fst)
  have hs : Integrable (fun p => g p ^ 2) (P.prod μ) := by
    refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun X =>
        (memLp_two_iff_integrable_sq (Foundations.Noise.memLp_eval hξ (f X)).aestronglyMeasurable).1
          (Foundations.Noise.memLp_eval hξ (f X))
    · have hnorm (X : Path) : (∫ ω, ‖g (ω, X) ^ 2‖ ∂P) = ‖f X‖ ^ 2 := by
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g (_, X))), g, pow_two]
        exact (hξ.integral_mul (f X) (f X)).trans (by rw [real_inner_self_eq_norm_sq, pow_two])
      simp_rw [hnorm]
      refine (integrable_const (C ^ 2)).mono' ((hf.norm.pow_const 2).aestronglyMeasurable) ?_
      exact ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hb X))).2 (hb X)
  have hg : Integrable g (P.prod μ) := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hs |>.integrable one_le_two
  refine hg.sub ((integrable_const (C ^ 2 / 2)).mono'
    (((hf.comp measurable_snd).norm.pow_const 2).div_const 2).aestronglyMeasurable ?_)
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hb p.2))).2 (hb p.2)) (by norm_num)

private theorem tailsMax_integrable_V
    {l : ℝ≥0∞} {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {f : ι → Path → NoiseSpace l} (hf : ∀ i, Measurable (f i))
    {μ : ι → Measure Path} (hμ : ∀ i, IsProbabilityMeasure (μ i)) (α : ι → ℝ)
    (hb : ∀ i, ∃ C, ∀ X, ‖f i X‖ ≤ C) :
    Integrable (tailsMax_V ξ f μ α) P := by
  let u (i : ι) (ω : Ω) :=
    Real.log (∫⁻ X, ENNReal.ofReal (tailsMax_full_weight ξ (f i) (ω, X)) ∂μ i).toReal + α i
  have hu (i : ι) : Integrable (u i) P := by
    let := hμ i
    obtain ⟨C, hC⟩ := hb i
    have hm : Measurable (Function.uncurry (fun ω X => ξ (f i X) ω - ‖f i X‖ ^ 2 / 2)) :=
      (hξ.measurable_uncurry.comp (((hf i).comp measurable_snd).prodMk measurable_fst)).sub
        ((((hf i).comp measurable_snd).norm.pow_const 2).div_const 2)
    exact (tailsMax_integrable_log hm (tailsMax_integrable_exponent hξ (hf i) hC (μ i))
      (fun X => tailsMax_wick_mean hξ (f i X))).add (integrable_const (α i))
  refine (integrable_finsetSum Finset.univ fun i _ => (hu i).abs).mono'
    (tailsMax_measurable_V hξ hf hμ α).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => u i ω)
  change ‖⨆ i, u i ω‖ ≤ ∑ i, |u i ω|
  rw [tailsMax_ciSup_eq_finset_sup, hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (u j ω)) (Finset.mem_univ i)

/-- The first conclusion of Lemma 8.2, for deterministic probability laws on paths. -/
public theorem concavityTails_partMax : ConcavityTails.partMax.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ n hn α I s t μ _ hI hJpos hμ
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : SeparableSpace (NoiseSpace l) := Foundations.Law.separable l
  let : SigmaFinite (spaceTimeMeasure l) := by unfold spaceTimeMeasure; infer_instance
  let J (i : Fin n) := I i ∩ Set.Icc (s i) (t i)
  let f (i : Fin n) := pathProfile η d v l (J i)
  have hJ (i : Fin n) : MeasurableSet (J i) := (hI i).inter measurableSet_Icc
  have hJf (i : Fin n) : volume (J i) < ⊤ :=
    ((Metric.isBounded_Icc (s i) (t i)).subset Set.inter_subset_right).measure_lt_top
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hf (i : Fin n) : Measurable (f i) :=
    (Foundations.pathProfile η d v l hd hv.le hl (J i) (hJ i) (hJf i)).2.1.measurable
  have hsq (i : Fin n) (X : Path) :
      ‖f i X‖ ^ 2 = pairPotential η d v 0 * (volume (J i)).toReal :=
    tailsMax_profile_norm_sq η hd hv.le hdl (hJ i) (hJf i) X
  have hb (i : Fin n) : ∃ C, ∀ X, ‖f i X‖ ≤ C := by
    refine ⟨Real.sqrt (pairPotential η d v 0 * (volume (J i)).toReal), fun X => ?_⟩
    rw [← hsq i X, Real.sqrt_sq (norm_nonneg _)]
  have hwpos : 0 < pairPotential η d v 0 := by
    rw [pairPotential, rescale, smul_zero]
    exact mul_pos hv (mul_pos (inv_pos.2 (sq_pos_of_pos hd)) (KPZ.autocorr_zero_pos η))
  obtain ⟨h, hh⟩ := tailsMax_exists_positive_Lp (spaceTimeMeasure l)
  have hinner (i : Fin n) (X : Path) : 0 < ⟪h, f i X⟫_ℝ := by
    apply tailsMax_inner_positive hh (tailsMax_profile_nonneg η hd hv.le hl (hJ i) (hJf i) X)
    intro he
    change f i X = 0 at he
    have hc := mul_pos hwpos (ENNReal.toReal_pos (hJpos i).ne' (hJf i).ne)
    rw [← hsq i X, he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    exact (lt_irrefl 0) hc
  obtain ⟨e, he, hdense⟩ := Foundations.Noise.exists_dense_orthonormal_nonzero (H := NoiseSpace l)
  let W := tailsMax_V ξ f μ α
  have hW : Measurable W := tailsMax_measurable_V hξ.toIsWhiteNoise hf hμ α
  have hWi : Integrable W P := tailsMax_integrable_V hξ.toIsWhiteNoise hf hμ α hb
  have hE := tailsMax_law_ehrhard hξ.toIsWhiteNoise hf hμ α hb he hdense
  have hlow := tailsMax_lower_support hξ.toIsWhiteNoise he hdense hf hμ α hb hinner
  have hresult := tailsMax_ehrhard_conclusion hW hWi hE hlow
  have hEq : W = fun ω => ⨆ i, Real.log (lawMass η d v ξ (I i) (s i) (t i) (μ i) ω).toReal + α i := by
    funext ω
    unfold W tailsMax_V
    congr 1
    funext i
    simp only [lawMass, tailsMax_full_weight, tailsMax_wick, hsq, weight, f, J]
  change Integrable _ P ∧ _
  simpa only [hEq] using And.intro hWi hresult

end KPZ
