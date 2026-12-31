module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.Representation
import KPZ.Proofs.Foundations.BridgeTail
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Time differentiability of the kernel ratio

On a compact positive time interval, the derivative of the rescaled action has
an integrable bound from the bridge supremum and the first potential derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace KPZ.Foundations.FeynmanKacRegularity

private theorem integrable_stdBridge_norm :
    Integrable (fun b : C(I, Plane) => ‖b‖) stdBridge := by
  obtain ⟨C, c, hc, htail⟩ := stdBridgeTail
  refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
  have hm : AEMeasurable (fun b : C(I, Plane) => ‖b‖) stdBridge :=
    continuous_norm.aemeasurable
  have hnn : ∀ᵐ b : C(I, Plane) ∂stdBridge, 0 ≤ ‖b‖ := ae_of_all _ fun _ => norm_nonneg _
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_eq_lintegral_meas_lt stdBridge hnn hm]
  have hi := ((integrable_exp_neg_mul_sq hc).const_mul C).integrableOn (s := Ioi 0)
  have hi := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hi
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioi ?_) hi
  filter_upwards with z hz
  have hz₀ : (0 : ℝ) ≤ z := le_of_lt hz
  exact (measure_mono (fun b hb => by
    change z < ‖b‖ at hb
    change ∃ θ : I, z ≤ ‖b θ‖
    by_contra! h
    exact (not_le_of_gt hb) ((ContinuousMap.norm_le _ hz₀).2 fun θ => (h θ).le))).trans
      ((htail z hz₀).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))

private theorem integrable_bridges_norm (n : ℕ) :
    Integrable (fun b : Bridges n => ‖b‖) (bridgeLaw n) := by
  have hi (i : Fin n) : Integrable (fun b : Bridges n => ‖b i‖) (bridgeLaw n) :=
    (measurePreserving_eval (fun _ : Fin n => stdBridge) i).integrable_comp_of_integrable
      integrable_stdBridge_norm
  refine (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg b)]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (b i))).2
  exact fun i => Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)

private theorem evaluation_norm_le {n : ℕ} (b : Bridges n) (u : I) :
    ‖(fun i => b i u : Config n)‖ ≤ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun i =>
    (ContinuousMap.norm_coe_le_norm (b i) u).trans (norm_le_pi_norm b i)

private theorem timeLaw_real_univ : timeLaw.real univ = 1 := by
  simp [Measure.real, Real.volume_Ioc]

private theorem action_time_deriv {n : ℕ} {V : Config n → ℝ}
    (hV : ContDiff ℝ 1 V) {M D : ℝ} (hM : ∀ z, ‖V z‖ ≤ M)
    (hD : ∀ z, ‖fderiv ℝ V z‖ ≤ D) (x y : Config n) (b : Bridges n)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, HasDerivAt (fun s => action V s x y b) a r ∧
      ‖a‖ ≤ M + (r * (2 * Real.sqrt r)⁻¹) * D * ‖b‖ := by
  let g (θ : ℝ) : Config n := fun i => b i (Set.projIcc 0 1 zero_le_one θ)
  let F (u θ : ℝ) := V (position 0 x y b θ + u • g θ)
  let F' (u θ : ℝ) := fderiv ℝ V (position 0 x y b θ + u • g θ) (g θ)
  let J (u : ℝ) := ∫ θ, F u θ ∂timeLaw
  have hg : Continuous g := continuous_pi fun i =>
    (b i).continuous.comp (continuous_projIcc (h := zero_le_one))
  have hp : Continuous (fun θ => position 0 x y b θ) :=
    (continuous_position n).comp
      ((continuous_const (y := (((0, x, y) : FeynmanKac.Params n), b))).prodMk continuous_id)
  have hc (u : ℝ) : Continuous (fun θ => position 0 x y b θ + u • g θ) :=
    hp.add (hg.const_smul u)
  have hf (u : ℝ) : Continuous (F u) := hV.continuous.comp (hc u)
  have hf' (u : ℝ) : Continuous (F' u) :=
    (hV.continuous_fderiv (by simp) |>.comp (hc u)).clm_apply hg
  have hbound (u θ : ℝ) : ‖F' u θ‖ ≤ D * ‖b‖ :=
    ((fderiv ℝ V _).le_opNorm _).trans
      (mul_le_mul (hD _) (evaluation_norm_le b _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0)))
  have hdiff (u θ : ℝ) : HasDerivAt (fun s => F s θ) (F' u θ) u := by
    have hu : HasDerivAt (fun s : ℝ => position 0 x y b θ + s • g θ) (g θ) u := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id u).smul_const (g θ)).const_add (position 0 x y b θ)
    exact ((hV.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u hu
  have hJ : HasDerivAt J (∫ θ, F' (Real.sqrt r) θ ∂timeLaw) (Real.sqrt r) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => D * ‖b‖)
      univ_mem (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
      (Integrable.of_bound (hf _).aestronglyMeasurable M (ae_of_all _ fun θ => hM _))
      (hf' _).aestronglyMeasurable
      (ae_of_all _ fun θ u _ => hbound u θ)
      (integrable_const _) (ae_of_all _ fun θ u _ => hdiff u θ)).2
  have ha (s : ℝ) : action V s x y b = s * J (Real.sqrt s) := by
    unfold action J
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun θ => ?_
    unfold F position g
    simp only [Real.sqrt_zero, zero_smul, add_zero]
  have h := (hasDerivAt_id r).fun_mul (hJ.comp r (Real.hasDerivAt_sqrt hr.ne'))
  refine ⟨J (Real.sqrt r) + r * ((∫ θ, F' (Real.sqrt r) θ ∂timeLaw) *
      (2 * Real.sqrt r)⁻¹), ?_, ?_⟩
  · simpa only [ha, id_eq, one_mul, one_div, Function.comp_apply] using h
  · have h₁ : ‖J (Real.sqrt r)‖ ≤ M := by
      simpa only [J, timeLaw_real_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := timeLaw) (ae_of_all _ fun θ => hM
          (position 0 x y b θ + Real.sqrt r • g θ)))
    have h₂ : ‖∫ θ, F' (Real.sqrt r) θ ∂timeLaw‖ ≤ D * ‖b‖ := by
      simpa only [timeLaw_real_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := timeLaw) (ae_of_all _ (hbound (Real.sqrt r))))
    refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs r, abs_of_pos hr,
      Real.norm_eq_abs ((2 * Real.sqrt r)⁻¹), abs_of_nonneg (by positivity)]
    calc
      _ ≤ r * ((D * ‖b‖) * (2 * Real.sqrt r)⁻¹) := by gcongr
      _ = _ := by ring

private theorem exp_action_time_deriv {n : ℕ} {V : Config n → ℝ}
    (hV : ContDiff ℝ 1 V) {M D : ℝ} (hM : ∀ z, ‖V z‖ ≤ M)
    (hD : ∀ z, ‖fderiv ℝ V z‖ ≤ D) (x y : Config n) {t : ℝ} (ht : 0 < t)
    (b : Bridges n) (r : ℝ) (hr : r ∈ Ioo (t / 2) (t + 1)) :
    HasDerivAt (fun s => Real.exp (action V s x y b))
      (deriv (fun s => Real.exp (action V s x y b)) r) r ∧
      ‖deriv (fun s => Real.exp (action V s x y b)) r‖ ≤ Real.exp ((t + 1) * M) *
        (M + ((t + 1) * (2 * Real.sqrt (t / 2))⁻¹) * D * ‖b‖) := by
    have hM₀ := (norm_nonneg _).trans (hM 0)
    have hD₀ := (norm_nonneg _).trans (hD 0)
    have hr₀ : 0 < r := (half_pos ht).trans hr.1
    obtain ⟨a, ha, hab⟩ := action_time_deriv hV hM hD x y b hr₀
    have hE := ha.exp
    rw [hE.deriv]
    refine ⟨hE, ?_⟩
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    have hEa : Real.exp (action V r x y b) ≤ Real.exp ((t + 1) * M) := by
      apply Real.exp_le_exp.mpr
      refine (le_abs_self _).trans ((norm_action_le hM r x y b).trans ?_)
      rw [abs_of_pos hr₀]
      exact mul_le_mul_of_nonneg_right hr.2.le hM₀
    have hS : (2 * Real.sqrt r)⁻¹ ≤ (2 * Real.sqrt (t / 2))⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr; exact hr.1.le)
    refine mul_le_mul hEa (hab.trans ?_) (norm_nonneg _) (by positivity)
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hr.2.le hS (by positivity) (by linarith)) hD₀) (norm_nonneg _)

private theorem continuous_uncurry_weight {n : ℕ} {V : Config n → ℝ}
    (hV : Continuous V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (x y : Config n) :
    Continuous (fun p : Bridges n × ℝ => Real.exp (action V p.2 x y p.1)) := by
  have hp : Continuous (fun p : Bridges n × ℝ => (((p.2, x, y) : FeynmanKac.Params n), p.1)) :=
    (continuous_snd.prodMk (continuous_const (y := (x, y)))).prodMk continuous_fst
  exact Real.continuous_exp.comp ((continuous_action hV hM).comp hp)

private theorem measurable_weight_deriv {n : ℕ} {V : Config n → ℝ}
    (hV : ContDiff ℝ 1 V) {M D : ℝ} (hM : ∀ z, ‖V z‖ ≤ M)
    (hD : ∀ z, ‖fderiv ℝ V z‖ ≤ D) (x y : Config n) {t : ℝ} (ht : 0 < t) :
    Measurable (fun b : Bridges n => deriv (fun s => Real.exp (action V s x y b)) t) := by
  let W (b : Bridges n) (r : ℝ) := Real.exp (action V r x y b)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun k => by change 0 < ε k; unfold ε; positivity
  have hc (r : ℝ) : Continuous (fun b => W b r) :=
    (continuous_uncurry_weight hV.continuous hM x y).comp
      (continuous_id.prodMk (continuous_const (y := r)))
  refine measurable_of_tendsto_metrizable
    (f := fun k b => (ε k)⁻¹ * (W b (t + ε k) - W b t)) ?_ ?_
  · exact fun k => (continuous_const.mul ((hc (t + ε k)).sub (hc t))).measurable
  · rw [tendsto_pi_nhds]
    intro b
    have H := (exp_action_time_deriv hV hM hD x y ht b t
      ⟨by linarith, lt_add_one _⟩).1.tendsto_slope_zero_right
    change Tendsto (fun u : ℝ => u⁻¹ * (W b (t + u) - W b t)) (𝓝[>] 0)
      (𝓝 (deriv (W b) t)) at H
    exact H.comp he

public theorem differentiableAt_ratio_time {n : ℕ} {V : Config n → ℝ}
    (hV : ContDiff ℝ 1 V) {M D : ℝ} (hM : ∀ z, ‖V z‖ ≤ M)
    (hD : ∀ z, ‖fderiv ℝ V z‖ ≤ D) (x y : Config n) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun r => ratio V r x y) t := by
  let W (b : Bridges n) (r : ℝ) := Real.exp (action V r x y b)
  have hWp (r : ℝ) : Continuous (fun b => W b r) :=
    (continuous_uncurry_weight hV.continuous hM x y).comp
      (continuous_id.prodMk (continuous_const (y := r)))
  have hWm : Measurable (fun b => deriv (W b) t) :=
    measurable_weight_deriv hV hM hD x y ht
  have hs : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (lt_add_one _)
  let B (b : Bridges n) := Real.exp ((t + 1) * M) *
    (M + ((t + 1) * (2 * Real.sqrt (t / 2))⁻¹) * D * ‖b‖)
  have hBi : Integrable B (bridgeLaw n) := by
    exact ((integrable_const M).add ((integrable_bridges_norm n).const_mul _)).const_mul _
  have hWi : Integrable (fun b => W b t) (bridgeLaw n) := by
    refine Integrable.of_bound (hWp t).aestronglyMeasurable (Real.exp (t * M))
      (ae_of_all _ fun b => ?_)
    dsimp only [W]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans (by simpa only [abs_of_pos ht, Real.norm_eq_abs] using norm_action_le hM t x y b)
  have hd : HasDerivAt (fun r => ∫ b, W b r ∂bridgeLaw n)
      (∫ b, deriv (W b) t ∂bridgeLaw n) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r b => W b r)
      (F' := fun r b => deriv (W b) r) (bound := B) hs
      (Eventually.of_forall fun r => (hWp r).aestronglyMeasurable) hWi
      hWm.aestronglyMeasurable ?_ hBi ?_).2
    · exact ae_of_all _ fun b r hr => (exp_action_time_deriv hV hM hD x y ht b r hr).2
    · exact ae_of_all _ fun b r hr => (exp_action_time_deriv hV hM hD x y ht b r hr).1
  exact hd.differentiableAt

end KPZ.Foundations.FeynmanKacRegularity
