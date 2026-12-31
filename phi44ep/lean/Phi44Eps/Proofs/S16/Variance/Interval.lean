module

public import Phi44Eps.Statements.S16.Facts
public import Phi44Eps.Proofs.S16.Variance.Gradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Functional
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.S16.Variance.Mixture
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variance along the observations between two finite lengths

Paper `paper/phi44eps.tex`, Lemma 16.7 (line 6464). For `s₀ < r ≤ r' ≤ R`, `r' < ∞` and `F ∈ L²(R,h)`
`∫_r^{r'} α d_t E_{R,h}[|K_t^{1/2} ∂E_{t,h_t}[F]|²] dt/t = var(E_{r,h_r}[F]) - var(E_{r',h_{r'}}[F])` (`interval_identity`).
For bounded continuous functions this is the formula of Itô along the scales with `Ψ(x) = x²`. All terms are continuous quadratic forms on `L²(R,h)`: for the integral over `t` this follows from the identity itself, which
bounds it by the variance of `F`, with the lemma of Fatou. So the identity extends to `L²` by density.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction ContDiff

namespace Phi44Eps.Proofs.ObsVariance

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The integrand `α d_t E_{R,h}[|K_t^{1/2} ∂E_{t,h_t}[F]|²] / t`. -/
@[expose] noncomputable def scaleRate (M : ObsModel) (R : ℝ≥0∞) (h : M.Fld) (F : M.Fld × M.Fld → ℝ) (t : ℝ) : ℝ := M.α * M.d t * gradSq M R h F t / t

private theorem scaleRate_eq (F : M.Fld × M.Fld → ℝ) (t : ℝ) : scaleRate M R h F t = Scale.rate M.ε t * gradSq M R h F t := by
  change alphaExp M.ε * cutMass M.ε t * gradSq M R h F t / t = alphaExp M.ε * cutMass M.ε t / t * gradSq M R h F t
  ring

private theorem rate_pos (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) : 0 < Scale.rate M.ε t :=
  Scale.rate_pos hM.ε_nonneg (by linarith [hM.ε_le]) (hM.s₀_pos.trans ht)

theorem scaleRate_nonneg (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) (F : M.Fld × M.Fld → ℝ) : 0 ≤ scaleRate M R h F t := by
  rw [scaleRate_eq]
  exact mul_nonneg (rate_pos hM ht).le (gradSq_nonneg F)

/-! ### Bounded continuous functions -/

private theorem identity_bounded (hM : M.IsAdmissible) (hb : M.IsBase R h) {r r' : ℝ} (hr : M.s₀ < r) (hrr : r ≤ r') (hR : .ofReal r' ≤ R) (F : M.Fld × M.Fld →ᵇ ℝ) :
    IntervalIntegrable (scaleRate M R h F) volume r r' ∧ ∫ t in r..r', scaleRate M R h F t = meanVar M R h F r - meanVar M R h F r' := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  have hF : MemLp F 2 (M.fieldEtaLaw R h) := MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (.of_forall F.norm_coe_le_norm)
  have d1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have d2 (x : ℝ) : deriv (deriv fun x : ℝ => x ^ 2) x = 2 := by
    rw [d1]
    simp
  have hg : HasExpGrowth F := ⟨‖F‖, fun p => (F.norm_coe_le_norm p).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))⟩
  obtain ⟨-, h1, h2⟩ := scaleFunctional M.N M.ε M.g M.lam R h M.s₀ r r' hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hr hrr hR F (fun x => x ^ 2) F.continuous.measurable hg
    (by fun_prop) ⟨2, 0, fun x => by rw [d2]; simp⟩
  have e (t : ℝ) : alphaExp M.ε * cutMass M.ε t / t * ∫ k, deriv (deriv fun x : ℝ => x ^ 2) (scaleMean M.N M.ε M.g M.lam M.s₀ F t k) * scaleGradientSq M.N M.ε M.g M.lam M.s₀ F t k
      ∂torusObsLaw M.N M.ε M.g M.lam t R h = 2 * scaleRate M R h F t := by
    simp only [d2]
    rw [integral_const_mul, scaleRate_eq]
    change Scale.rate M.ε t * (2 * gradSq M R h F t) = _
    ring
  simp only [e] at h1 h2
  have v (t : ℝ) (ht : M.s₀ < t) (htR : .ofReal t ≤ R) : meanVar M R h F t = ∫ k, scaleMean M.N M.ε M.g M.lam M.s₀ F t k ^ 2 ∂torusObsLaw M.N M.ε M.g M.lam t R h - (∫ p, F p ∂M.fieldEtaLaw R h) ^ 2 := by
    have := isProbabilityMeasure_obsLaw hM t R h
    obtain ⟨a, b⟩ := memLp_condMean hM hb.chain ht.le htR hF
    rw [meanVar, variance_eq_sub a, b]
    rfl
  refine ⟨(h1.const_mul (1 / 2)).congr fun t _ => by ring, ?_⟩
  rw [v r hr ((ENNReal.ofReal_le_ofReal hrr).trans hR), v r' (hr.trans_le hrr) hR, sub_sub_sub_cancel_right, h2, intervalIntegral.integral_const_mul]
  ring

/-! ### Approximation -/

/-- The convergence of a quadratic form along an approximating sequence. -/
private theorem tendsto_form {a E : ℕ → ℝ} {A K C : ℝ} (ha : ∀ n, a n ≤ K) (hE : ∀ n, E n ≤ C * ((n + 1 : ℝ)⁻¹) ^ 2) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (δ : ℝ), 0 < δ → |A - a n| ≤ δ * a n + (1 + δ⁻¹) * E n) : Tendsto a atTop (𝓝 A) := by
  have h0 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ => (K + 2 * C) * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by simpa only [mul_zero] using h0.const_mul (K + 2 * C)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1)
  rw [Real.dist_eq, abs_sub_comm]
  set δ := (n + 1 : ℝ)⁻¹ with hδ
  have p : 0 < δ := by positivity
  have p1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have q : 0 ≤ 1 + δ⁻¹ := by positivity
  have e : (1 + δ⁻¹) * (C * δ ^ 2) = C * δ ^ 2 + C * δ := by
    field_simp
  have s : C * δ ^ 2 ≤ C * δ := mul_le_mul_of_nonneg_left (by nlinarith) hC
  have t1 := mul_le_mul_of_nonneg_left (ha n) p.le
  have t2 := mul_le_mul_of_nonneg_left (hE n) q
  have := h n δ p
  linarith

/-- Bounded continuous functions `F_n` with `var(F - F_n) ≤ (n+1)⁻²`. -/
theorem exists_approx (hM : M.IsAdmissible) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    ∃ u : ℕ → M.Fld × M.Fld →ᵇ ℝ, ∀ n, MemLp (u n) 2 (M.fieldEtaLaw R h) ∧ Var[F - ⇑(u n); M.fieldEtaLaw R h] ≤ ((n + 1 : ℝ)⁻¹) ^ 2 := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  have h1 (n : ℕ) := hF.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := .ofReal (n + 1 : ℝ)⁻¹) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose u hu hu' using h1
  refine ⟨u, fun n => ⟨hu' n, ?_⟩⟩
  have hd := hF.sub (hu' n)
  refine (variance_le_expectation_sq hd.aestronglyMeasurable).trans ?_
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu n)
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  have h3 : ∫ p, ((F - ⇑(u n)) ^ 2) p ∂M.fieldEtaLaw R h = (eLpNorm (F - ⇑(u n)) 2 (M.fieldEtaLaw R h)).toReal ^ 2 := by
    have h4 : 0 ≤ ∫ p, ((F - ⇑(u n)) ^ 2) p ∂M.fieldEtaLaw R h := integral_nonneg fun _ => sq_nonneg _
    have h5 : ∫ p, ‖(F - ⇑(u n)) p‖ ^ (2 : ℝ≥0∞).toReal ∂M.fieldEtaLaw R h = ∫ p, ((F - ⇑(u n)) ^ 2) p ∂M.fieldEtaLaw R h :=
      integral_congr_ae (.of_forall fun p => by simp)
    rw [hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, h5, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h4]
    norm_num
  rw [h3]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2

private theorem variance_approx_le (hM : M.IsAdmissible) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) {u : ℕ → M.Fld × M.Fld →ᵇ ℝ}
    (hu : ∀ n, MemLp (u n) 2 (M.fieldEtaLaw R h) ∧ Var[F - ⇑(u n); M.fieldEtaLaw R h] ≤ ((n + 1 : ℝ)⁻¹) ^ 2) (n : ℕ) :
    Var[u n; M.fieldEtaLaw R h] ≤ 2 * Var[F; M.fieldEtaLaw R h] + 2 := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  have h1 := abs_variance_sub_le (hu n).1 hF one_pos
  have h2 : Var[⇑(u n) - F; M.fieldEtaLaw R h] = Var[F - ⇑(u n); M.fieldEtaLaw R h] := by rw [← neg_sub, variance_neg]
  have h3 : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  have h4 := (abs_le.1 h1).2
  rw [h2, inv_one] at h4
  linarith [(hu n).2]

theorem abs_meanVar_sub_le (hM : M.IsAdmissible) (hb : IsChainBase R h) {t : ℝ} (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F F' : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    (hF' : MemLp F' 2 (M.fieldEtaLaw R h)) {δ : ℝ} (hδ : 0 < δ) : |meanVar M R h F t - meanVar M R h F' t| ≤ δ * meanVar M R h F' t + (1 + δ⁻¹) * meanVar M R h (F - F') t := by
  have := isProbabilityMeasure_obsLaw hM t R h
  have h1 := abs_variance_sub_le (memLp_condMean hM hb ht hR hF).1 (memLp_condMean hM hb ht hR hF').1 hδ
  have e : Var[(fun k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) k) - fun k => ∫ p, F' p ∂M.fieldEtaLaw (.ofReal t) k; M.obsLaw t R h] = meanVar M R h (F - F') t := by
    refine variance_congr ?_
    filter_upwards [ae_memLp_fieldEtaLaw hM hb ht hR hF, ae_memLp_fieldEtaLaw hM hb ht hR hF'] with k hk hk'
    have := isProbabilityMeasure_fieldEtaLaw hM (.ofReal t) k
    exact (integral_sub (hk.integrable one_le_two) (hk'.integrable one_le_two)).symm
  rwa [e] at h1

theorem tendsto_meanVar_approx (hM : M.IsAdmissible) (hb : IsChainBase R h) {t : ℝ} (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    {u : ℕ → M.Fld × M.Fld →ᵇ ℝ} (hu : ∀ n, MemLp (u n) 2 (M.fieldEtaLaw R h) ∧ Var[F - ⇑(u n); M.fieldEtaLaw R h] ≤ ((n + 1 : ℝ)⁻¹) ^ 2) :
    Tendsto (fun n => meanVar M R h (u n) t) atTop (𝓝 (meanVar M R h F t)) :=
  tendsto_form (fun n => (meanVar_le hM hb ht hR (hu n).1).trans (variance_approx_le hM hF hu n))
    (fun n => ((meanVar_le hM hb ht hR (hF.sub (hu n).1)).trans (hu n).2).trans_eq (one_mul _).symm) zero_le_one fun n _ hδ => abs_meanVar_sub_le hM hb ht hR hF (hu n).1 hδ

private theorem tendsto_gradSq_approx (hM : M.IsAdmissible) (hb : M.IsBase R h) {t : ℝ} (ht : M.s₀ < t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    {u : ℕ → M.Fld × M.Fld →ᵇ ℝ} (hu : ∀ n, MemLp (u n) 2 (M.fieldEtaLaw R h) ∧ Var[F - ⇑(u n); M.fieldEtaLaw R h] ≤ ((n + 1 : ℝ)⁻¹) ^ 2) :
    Tendsto (fun n => gradSq M R h (u n) t) atTop (𝓝 (gradSq M R h F t)) := by
  obtain ⟨C, hC, h1⟩ := exists_gradSq_le hM hb ht hR
  exact tendsto_form (fun n => (h1 _ (hu n).1).trans (mul_le_mul_of_nonneg_left (variance_approx_le hM hF hu n) hC))
    (fun n => (h1 _ (hF.sub (hu n).1)).trans (mul_le_mul_of_nonneg_left (hu n).2 hC)) hC fun n _ hδ => abs_gradSq_sub_le hM hb ht hR hF (hu n).1 hδ

/-- The bound for the integral over the lengths, by the lemma of Fatou. -/
private theorem integrable_scaleRate (hM : M.IsAdmissible) (hb : M.IsBase R h) {r r' : ℝ} (hr : M.s₀ < r) (hrr : r ≤ r') (hR : .ofReal r' ≤ R) {F : M.Fld × M.Fld → ℝ}
    (hF : MemLp F 2 (M.fieldEtaLaw R h)) : IntegrableOn (scaleRate M R h F) (Ioc r r') ∧ ∫ t in Ioc r r', scaleRate M R h F t ≤ Var[F; M.fieldEtaLaw R h] := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  obtain ⟨u, hu⟩ := exists_approx hM hF
  have hrR : ENNReal.ofReal r ≤ R := (ENNReal.ofReal_le_ofReal hrr).trans hR
  have i (n : ℕ) : IntegrableOn (scaleRate M R h (u n)) (Ioc r r') := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrr).1 (identity_bounded hM hb hr hrr hR (u n)).1
  have n0 (F : M.Fld × M.Fld → ℝ) : ∀ᵐ t ∂volume.restrict (Ioc r r'), 0 ≤ scaleRate M R h F t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => scaleRate_nonneg hM (hr.trans ht.1) F)
  have lim : ∀ᵐ t ∂volume.restrict (Ioc r r'), Tendsto (fun n => scaleRate M R h (u n) t) atTop (𝓝 (scaleRate M R h F t)) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => by
      simp only [scaleRate_eq]
      exact (tendsto_gradSq_approx hM hb (hr.trans ht.1) ((ENNReal.ofReal_le_ofReal ht.2).trans hR) hF hu).const_mul _)
  have m : AEStronglyMeasurable (scaleRate M R h F) (volume.restrict (Ioc r r')) := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (i n).aestronglyMeasurable) lim
  have b (n : ℕ) : ∫⁻ t in Ioc r r', .ofReal (scaleRate M R h (u n) t) ≤ .ofReal (Var[u n; M.fieldEtaLaw R h]) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (i n) (n0 _), ← intervalIntegral.integral_of_le hrr, (identity_bounded hM hb hr hrr hR (u n)).2]
    exact ENNReal.ofReal_le_ofReal ((sub_le_self _ (meanVar_nonneg _)).trans (meanVar_le hM hb.chain hr.le hrR (hu n).1))
  have hv : Tendsto (fun n => Var[u n; M.fieldEtaLaw R h]) atTop (𝓝 Var[F; M.fieldEtaLaw R h]) :=
    tendsto_form (variance_approx_le hM hF hu) (fun n => (hu n).2.trans_eq (one_mul _).symm) zero_le_one fun n _ hδ => abs_variance_sub_le hF (hu n).1 hδ
  have f : ∫⁻ t in Ioc r r', .ofReal (scaleRate M R h F t) ≤ .ofReal Var[F; M.fieldEtaLaw R h] := by
    calc ∫⁻ t in Ioc r r', .ofReal (scaleRate M R h F t) = ∫⁻ t in Ioc r r', liminf (fun n => ENNReal.ofReal (scaleRate M R h (u n) t)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [lim] with t ht using ((ENNReal.continuous_ofReal.tendsto _).comp ht).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ t in Ioc r r', ENNReal.ofReal (scaleRate M R h (u n) t)) atTop := lintegral_liminf_le' fun n => (i n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal Var[u n; M.fieldEtaLaw R h]) atTop := liminf_le_liminf (.of_forall b)
      _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hv).liminf_eq
  have hi : IntegrableOn (scaleRate M R h F) (Ioc r r') := ⟨m, (hasFiniteIntegral_iff_ofReal (n0 F)).2 (f.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (n0 F)] at f
  exact (ENNReal.ofReal_le_ofReal_iff (variance_nonneg _ _)).1 f

/-- **The variance along the observations between two finite lengths.** -/
theorem interval_identity (hM : M.IsAdmissible) (hb : M.IsBase R h) {r r' : ℝ} (hr : M.s₀ < r) (hrr : r ≤ r') (hR : .ofReal r' ≤ R) {F : M.Fld × M.Fld → ℝ}
    (hF : MemLp F 2 (M.fieldEtaLaw R h)) : IntegrableOn (scaleRate M R h F) (Ioc r r') ∧ ∫ t in Ioc r r', scaleRate M R h F t = meanVar M R h F r - meanVar M R h F r' := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  obtain ⟨u, hu⟩ := exists_approx hM hF
  have hrR : ENNReal.ofReal r ≤ R := (ENNReal.ofReal_le_ofReal hrr).trans hR
  have i (G : M.Fld × M.Fld → ℝ) (hG : MemLp G 2 (M.fieldEtaLaw R h)) := integrable_scaleRate hM hb hr hrr hR hG
  refine ⟨(i F hF).1, ?_⟩
  have h1 : Tendsto (fun n => ∫ t in Ioc r r', scaleRate M R h (u n) t) atTop (𝓝 (∫ t in Ioc r r', scaleRate M R h F t)) := by
    refine tendsto_form (fun n => ((i _ (hu n).1).2).trans (variance_approx_le hM hF hu n)) (fun n => ((i _ (hF.sub (hu n).1)).2.trans (hu n).2).trans_eq (one_mul _).symm) zero_le_one fun n δ hδ => ?_
    have a := (i F hF).1
    have a' := (i _ (hu n).1).1
    have a'' := (i _ (hF.sub (hu n).1)).1
    rw [← integral_sub a a', ← integral_const_mul, ← integral_const_mul, ← integral_add (a'.const_mul _) (a''.const_mul _)]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (a.sub a').abs ((a'.const_mul _).add (a''.const_mul _)) measurableSet_Ioc fun t ht => ?_)
    have h2 := abs_gradSq_sub_le hM hb (hr.trans ht.1) ((ENNReal.ofReal_le_ofReal ht.2).trans hR) hF (hu n).1 hδ
    have h3 := mul_le_mul_of_nonneg_left h2 (rate_pos hM (hr.trans ht.1)).le
    simp only [scaleRate_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (rate_pos hM (hr.trans ht.1))]
    exact h3.trans_eq (by ring)
  have h2 : Tendsto (fun n => ∫ t in Ioc r r', scaleRate M R h (u n) t) atTop (𝓝 (meanVar M R h F r - meanVar M R h F r')) := by
    refine ((tendsto_meanVar_approx hM hb.chain hr.le hrR hF hu).sub (tendsto_meanVar_approx hM hb.chain (hr.le.trans hrr) hR hF hu)).congr fun n => ?_
    rw [← intervalIntegral.integral_of_le hrr]
    exact (identity_bounded hM hb hr hrr hR (u n)).2.symm
  exact tendsto_nhds_unique h1 h2

end Phi44Eps.Proofs.ObsVariance
