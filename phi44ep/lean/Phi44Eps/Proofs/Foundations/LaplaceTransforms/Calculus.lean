module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Calculus with Laplace transforms

Proof of `LaplaceTransformCalculus.Stmt` (paper lines 5751, 5770–5782, 5904–5926, 7590): continuity and the derivative by dominated convergence, the two formulas for the
response by Fubini's theorem, and the monotone limit of the difference quotient by Fatou's lemma.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LaplaceTransforms

variable {σ : Measure ℝ} {L : ℝ → ℝ}

private theorem ae_nonneg (h : σ (Iio 0) = 0) : ∀ᵐ u ∂σ, 0 ≤ u := by
  refine (measure_eq_zero_iff_ae_notMem.1 h).mono fun u hu => ?_
  simpa using hu

private theorem exp_le_one {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : Real.exp (-u * t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hu ht])

/-- `u e^{-us} ≤ 1/s`. -/
private theorem mul_exp_le {u s : ℝ} (hs : 0 < s) : u * Real.exp (-u * s) ≤ s⁻¹ := by
  have h1 : u * s ≤ Real.exp (u * s) := by linarith [Real.add_one_le_exp (u * s)]
  have h2 : Real.exp (u * s) * Real.exp (-u * s) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : u * s * Real.exp (-u * s) ≤ 1 := h2 ▸ mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← one_div, le_div_iff₀ hs]
  linarith

private theorem quotient_le_one {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) : ‖u / (u + κ)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

private theorem integrable_exp [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u => Real.exp (-u * t)) σ := by
  refine Integrable.of_bound (by fun_prop) 1 (hσ.mono fun u hu => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_le_one hu ht

private theorem continuousOn_transform (h : IsLaplaceTransform σ L) : ContinuousOn L (Ici 0) := by
  have := h.isFiniteMeasure
  refine ContinuousOn.congr ?_ fun t ht => h.eq t ht
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun t _ => by fun_prop) (fun t ht => ?_) (integrable_const _)
    (.of_forall fun u => by fun_prop)
  refine (ae_nonneg h.nonneg).mono fun u hu => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_le_one hu ht

private theorem derivative (h : IsLaplaceTransform σ L) {t : ℝ} (ht : 0 < t) :
    Integrable (fun u => u * Real.exp (-u * t)) σ ∧ HasDerivAt L (-∫ u, u * Real.exp (-u * t) ∂σ) t := by
  have := h.isFiniteMeasure
  have hσ := ae_nonneg h.nonneg
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := fun s u => Real.exp (-u * s))
    (F' := fun s u => -(u * Real.exp (-u * s))) (x₀ := t) (s := Ioi (t / 2)) (bound := fun _ => (t / 2)⁻¹)
    (Ioi_mem_nhds (by linarith)) (.of_forall fun s => by fun_prop) (integrable_exp hσ ht.le) (by fun_prop)
    (hσ.mono fun u hu s hs => ?_) (integrable_const _) (.of_forall fun u s _ => ?_)
  · refine ⟨by simpa using key.1.neg, ?_⟩
    rw [← integral_neg]
    refine key.2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using h.eq s (le_of_lt hs)
  · have hs' : 0 < s := lt_trans (by linarith) hs
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
    exact (mul_exp_le hs').trans (inv_anti₀ (by linarith) (le_of_lt hs))
  · have h1 : HasDerivAt (fun s : ℝ => -u * s) (-u) s := by simpa using (hasDerivAt_id s).const_mul (-u)
    convert h1.exp using 1
    ring

/-- Fubini's theorem: `∫₀^∞ e^{-κt} ∫ a(u) e^{-ut} dσ dt = ∫ a(u)/(u+κ) dσ`. -/
private theorem laplace_fubini [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) {κ : ℝ} (hκ : 0 < κ) {a : ℝ → ℝ} (ha : Measurable a)
    (ha0 : ∀ u, 0 ≤ u → 0 ≤ a u) (hint : Integrable (fun u => a u / (u + κ)) σ) :
    IntegrableOn (fun t => Real.exp (-κ * t) * ∫ u, a u * Real.exp (-u * t) ∂σ) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * ∫ u, a u * Real.exp (-u * t) ∂σ = ∫ u, a u / (u + κ) ∂σ := by
  have hform : ∀ t : ℝ, Real.exp (-κ * t) * ∫ u, a u * Real.exp (-u * t) ∂σ = ∫ u, a u * Real.exp (-(u + κ) * t) ∂σ := by
    intro t
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change Real.exp (-κ * t) * (a u * Real.exp (-u * t)) = a u * Real.exp (-(u + κ) * t)
    rw [show -(u + κ) * t = -κ * t + -u * t by ring, Real.exp_add]
    ring
  have hinner : ∀ u, 0 ≤ u → ∫ t in Ioi (0 : ℝ), a u * Real.exp (-(u + κ) * t) = a u / (u + κ) := by
    intro u hu
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hprod : Integrable (Function.uncurry fun t u => a u * Real.exp (-(u + κ) * t)) ((volume.restrict (Ioi 0)).prod σ) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
    · refine hσ.mono fun u hu => ?_
      have hneg : -(u + κ) < 0 := by linarith
      exact (integrableOn_exp_mul_Ioi hneg 0).const_mul (a u)
    · refine hint.congr (hσ.mono fun u hu => ?_)
      change a u / (u + κ) = ∫ t in Ioi (0 : ℝ), ‖a u * Real.exp (-(u + κ) * t)‖
      rw [← hinner u hu]
      refine integral_congr_ae (.of_forall fun t => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (ha0 u hu) (Real.exp_pos _).le)).symm
  simp_rw [hform]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  exact integral_congr_ae (hσ.mono fun u hu => hinner u hu)

private theorem integrable_quotient [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun u => u / (u + κ)) σ :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (hσ.mono fun _ hu => quotient_le_one hu hκ)

private theorem response_derivative [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (fun k => ∫ u, u / (u + k) ∂σ) (-∫ u, u / (u + κ) ^ 2 ∂σ) κ := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := fun k u => u / (u + k))
    (F' := fun k u => -(u / (u + k) ^ 2)) (x₀ := κ) (s := Ioi (κ / 2)) (bound := fun _ => (κ / 2)⁻¹)
    (Ioi_mem_nhds (by linarith)) (.of_forall fun k => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_quotient hσ hκ)
    (Measurable.aestronglyMeasurable (by fun_prop)) (hσ.mono fun u hu k hk => ?_) (integrable_const _) (hσ.mono fun u hu k hk => ?_)).2
  · have hk0 : 0 < k := lt_trans (by linarith) hk
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (inv_anti₀ (by linarith) (le_of_lt hk))
    rw [← one_div, div_le_div_iff₀ (by positivity) hk0]
    nlinarith [mul_nonneg hu hk0.le, sq_nonneg u, sq_nonneg k]
  · have hk0 : 0 < k := lt_trans (by linarith) hk
    have h1 : HasDerivAt (fun k : ℝ => u + k) 1 k := (hasDerivAt_id k).const_add u
    have h2 := (hasDerivAt_const k u).fun_div h1 (by positivity)
    convert h2 using 1
    ring

private theorem response_zero [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) :
    Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) (𝓝[>] 0) (𝓝 (σ.real (Ioi 0))) := by
  have hlim : ∫ u, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u ∂σ = σ.real (Ioi 0) := by
    rw [integral_indicator measurableSet_Ioi]
    simp
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun k => Measurable.aestronglyMeasurable (by fun_prop))
    ?_ (integrable_const _) (hσ.mono fun u hu => ?_)
  · filter_upwards [self_mem_nhdsWithin] with k hk using hσ.mono fun u hu => quotient_le_one hu hk
  · rcases hu.eq_or_lt with rfl | hu
    · simp
    · rw [indicator_of_mem (mem_Ioi.2 hu)]
      have h1 : Tendsto (fun k : ℝ => u / (u + k)) (𝓝 0) (𝓝 (u / (u + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using hu.ne')
      rw [add_zero, div_self hu.ne'] at h1
      exact h1.mono_left nhdsWithin_le_nhds

private theorem response_top [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 ≤ u) :
    Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := σ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun k => Measurable.aestronglyMeasurable (by fun_prop))
    ?_ (integrable_const _) (.of_forall fun u => ?_)
  · filter_upwards [Ioi_mem_atTop 0] with k hk using hσ.mono fun u hu => quotient_le_one hu hk
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ u tendsto_id)

private theorem difference_quotient (h : IsLaplaceTransform σ L) {t : ℝ} (ht : 0 < t) :
    Integrable (fun u => (1 - Real.exp (-u * t)) / t) σ ∧ (L 0 - L t) / t = ∫ u, (1 - Real.exp (-u * t)) / t ∂σ := by
  have := h.isFiniteMeasure
  have hσ := ae_nonneg h.nonneg
  have hi := integrable_exp hσ ht.le
  refine ⟨((integrable_const 1).sub hi).div_const t, ?_⟩
  rw [integral_div, integral_sub (integrable_const 1) hi, h.eq 0 le_rfl, h.eq t ht.le]
  simp

/-- `(1 - e^{-ut})/t` decreases in `t`, since the exponential function is convex. -/
private theorem kernel_antitone {u s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (1 - Real.exp (-u * t)) / t ≤ (1 - Real.exp (-u * s)) / s := by
  have ht : 0 < t := hs.trans_le hst
  have hc := convexOn_exp.2 (mem_univ (-u * t)) (mem_univ 0) (div_nonneg hs.le ht.le) (sub_nonneg.2 ((div_le_one ht).2 hst))
    (by ring)
  have he : (s / t) • (-u * t) + (1 - s / t) • (0 : ℝ) = -u * s := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [he] at hc
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc
  rw [le_div_iff₀ hs]
  calc (1 - Real.exp (-u * t)) / t * s = s / t - s / t * Real.exp (-u * t) := by ring
    _ ≤ 1 - Real.exp (-u * s) := by linarith

private theorem quotient_antitone (h : IsLaplaceTransform σ L) : AntitoneOn (fun t : ℝ => (L 0 - L t) / t) (Ioi 0) := by
  intro s hs t ht hst
  obtain ⟨is, es⟩ := difference_quotient h hs
  obtain ⟨it, et⟩ := difference_quotient h ht
  change (L 0 - L t) / t ≤ (L 0 - L s) / s
  rw [es, et]
  exact integral_mono it is fun u => kernel_antitone hs hst

private theorem kernel_tendsto (u : ℝ) : Tendsto (fun t : ℝ => (1 - Real.exp (-u * t)) / t) (𝓝[>] 0) (𝓝 u) := by
  have h1 : HasDerivAt (fun s : ℝ => -u * s) (-u) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-u)
  have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-u * s)) u 0 := by
    convert h1.exp.const_sub 1 using 1
    simp
  have h3 := h2.tendsto_slope_zero_right
  refine h3.congr fun t => ?_
  simp [div_eq_inv_mul]

private theorem quotient_tendsto (h : IsLaplaceTransform σ L) :
    Tendsto (fun t : ℝ => ENNReal.ofReal ((L 0 - L t) / t)) (𝓝[>] 0) (𝓝 (∫⁻ u, ENNReal.ofReal u ∂σ)) := by
  have hσ := ae_nonneg h.nonneg
  have heq : ∀ t : ℝ, 0 < t → ENNReal.ofReal ((L 0 - L t) / t) = ∫⁻ u, ENNReal.ofReal ((1 - Real.exp (-u * t)) / t) ∂σ := by
    intro t ht
    obtain ⟨hi, he⟩ := difference_quotient h ht
    rw [he, ofReal_integral_eq_lintegral_ofReal hi]
    exact hσ.mono fun u hu => div_nonneg (sub_nonneg.2 (exp_le_one hu ht.le)) ht.le
  have hev : (fun t : ℝ => ∫⁻ u, ENNReal.ofReal ((1 - Real.exp (-u * t)) / t) ∂σ) =ᶠ[𝓝[>] 0]
      fun t : ℝ => ENNReal.ofReal ((L 0 - L t) / t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using (heq t ht).symm
  refine Tendsto.congr' hev ?_
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun t => by fun_prop)
    refine lintegral_congr fun u => ?_
    exact ((ENNReal.continuous_ofReal.tendsto u).comp (kernel_tendsto u)).liminf_eq.symm
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ ht]
    linarith [Real.add_one_le_exp (-u * t)]

end LaplaceTransforms

open LaplaceTransforms in
/-- **Calculus with Laplace transforms** (paper lines 5751, 5770–5782, 5904–5926, 7590). -/
public theorem laplaceTransformCalculus : Phi44Eps.LaplaceTransformCalculus.Stmt := by
  intro σ L h
  have := h.isFiniteMeasure
  have hσ := ae_nonneg h.nonneg
  refine ⟨continuousOn_transform h, fun t ht => derivative h ht, fun κ hκ => ?_, response_zero hσ, response_top hσ, quotient_antitone h,
    quotient_tendsto h⟩
  have hq := integrable_quotient hσ hκ
  have hr : Integrable (fun u => 1 / (u + κ)) σ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / κ) (hσ.mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hκ (by linarith)
  obtain ⟨i1, e1⟩ := laplace_fubini hσ hκ measurable_id (fun _ hu => hu) hq
  obtain ⟨i2, e2⟩ := laplace_fubini hσ hκ (measurable_const (a := (1 : ℝ))) (fun _ _ => zero_le_one) hr
  have c1 : EqOn (fun t => Real.exp (-κ * t) * ∫ u, id u * Real.exp (-u * t) ∂σ) (fun t => Real.exp (-κ * t) * -deriv L t) (Ioi 0) := by
    intro t ht
    simp only [(derivative h ht).2.deriv, neg_neg, id]
  have c2 : EqOn (fun t => Real.exp (-κ * t) * ∫ u, 1 * Real.exp (-u * t) ∂σ) (fun t => Real.exp (-κ * t) * L t) (Ioi 0) := by
    intro t ht
    simp only [h.eq t (le_of_lt ht), one_mul]
  refine ⟨i1.congr_fun c1 measurableSet_Ioi, ?_, i2.congr_fun c2 measurableSet_Ioi, ?_, response_derivative hσ hκ⟩
  · rw [← setIntegral_congr_fun measurableSet_Ioi c1, e1]
    rfl
  · rw [← setIntegral_congr_fun measurableSet_Ioi c2, e2, h.eq 0 le_rfl, ← integral_const_mul, ← integral_sub (integrable_exp hσ le_rfl) (hr.const_mul κ)]
    refine integral_congr_ae (hσ.mono fun u hu => ?_)
    have : u + κ ≠ 0 := by positivity
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring

end Phi44Eps.Proofs
