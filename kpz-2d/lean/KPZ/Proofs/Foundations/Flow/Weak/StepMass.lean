module

public import KPZ.Defs.Flow
public import KPZ.Proofs.Foundations.Flow.Weak.BridgeStep
public import Mathlib.MeasureTheory.Measure.Tilted
import KPZ.Proofs.Foundations.Flow.Weak.Gaussian
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rewriting the Feynman–Kac mass for one step

Equations (8.2), (8.3) and (8.4) in Section 8.2
give the mass as the Gaussian average over the starting point and the bridge.
The deterministic heat term normalizes the tilted path law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem lintegral_startPath {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (x : Plane)
    {G : Plane × Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y, ENNReal.ofReal (heatKernel τ (x - y)) *
      ∫⁻ X, G (y, X) ∂bridge s (s + τ) y x) =
    ∫⁻ p, G (x + Real.sqrt τ • p.1, flowStepPath s τ x p) ∂flowStepLaw := by
  let f (z : Plane) := x + Real.sqrt τ • z
  have hf : Measurable f := (continuous_const.add
    (continuous_id.const_smul (Real.sqrt τ)) : Continuous fun z : Plane => x + Real.sqrt τ • z).measurable
  let F (z : Plane × C(unitInterval, Plane)) := G (z.1, bridgePath s (s + τ) z.1 x z.2)
  have hF : Measurable F :=
    hG.comp (measurable_fst.prodMk ((Measurability.measurable_bridgePath s (s + τ)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))
  have he (y : Plane) :
      (∫⁻ X, G (y, X) ∂bridge s (s + τ) y x) = ∫⁻ b, F (y, b) ∂KPZ.stdBridge := by
    have hm : Measurable (fun X => G (y, X)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    have hc : Measurable (fun b : C(unitInterval, Plane) => ((y, x), b)) :=
      measurable_const.prodMk measurable_id
    have hbridge : Measurable (bridgePath s (s + τ) y x) :=
      (Measurability.measurable_bridgePath s (s + τ)).comp hc
    rw [bridge]
    exact lintegral_map hm hbridge
  simp only [he]
  have hheat : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel τ (x - y))) := by
    unfold heatKernel
    fun_prop
  have hm : Measurable (fun y => ∫⁻ b, F (y, b) ∂KPZ.stdBridge) := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ y, (∫⁻ b, F (y, b) ∂KPZ.stdBridge) ∂volume.withDensity
        (fun y => ENNReal.ofReal (heatKernel τ (x - y))) := by
      simpa only [Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul volume hheat hm).symm
    _ = ∫⁻ z, ∫⁻ b, F (f z, b) ∂KPZ.stdBridge ∂stdGaussian Plane := by
      rw [← flowWeak_gaussian_start hτ x]
      exact lintegral_map hm hf
    _ = _ := by
      unfold flowStepLaw
      exact (lintegral_prod _ (hF.comp ((hf.comp measurable_fst).prodMk measurable_snd)).aemeasurable).symm

omit [IsProbabilityMeasure P] in
private theorem lintegral_flow (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (h : Height) (x : Plane) (ω : Ω) :
    evolve η d v ξ s (s + τ) h ω x =
      Real.log (∫⁻ p, ENNReal.ofReal (weight η d v ξ (Icc s (s + τ))
        (flowStepPath s τ x p) ω * Real.exp (h (x + Real.sqrt τ • p.1))) ∂flowStepLaw).toReal := by
  rw [evolve, ite_eq_left (lt_add_of_pos_right _ hτ)]
  let F (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc s (s + τ)) X ω)
  have hp : Continuous (pathProfile η d v l (Icc s (s + τ))) :=
    Profile.continuous_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top
  have hξp : Measurable (fun X : Path => ξ (pathProfile η d v l (Icc s (s + τ)) X) ω) :=
    hξ.measurable_uncurry.comp (hp.measurable.prodMk measurable_const)
  have hf : Measurable F := (Real.continuous_exp.measurable.comp (hξp.sub_const _)).ennreal_ofReal
  let G (p : Plane × Path) := F p.2 * ENNReal.ofReal (Real.exp (h p.1))
  have hg : Measurable G :=
    (hf.comp measurable_snd).mul ((Real.continuous_exp.measurable.comp
      (h.continuous.measurable.comp measurable_fst)).ennreal_ofReal)
  have he := lintegral_startPath hτ s x hg
  congr 2
  simp only [transitionKernel, inter_self, show s + τ - s = τ by ring]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (heatKernel τ (x - y)) * ∫⁻ X, G (y, X) ∂bridge s (s + τ) y x := by
      apply lintegral_congr
      intro y
      simp only [G, lintegral_mul_const _ hf, mul_assoc, F]
    _ = _ := by
      rw [he]
      apply lintegral_congr
      intro p
      have hw : 0 ≤ weight η d v ξ (Icc s (s + τ)) (flowStepPath s τ x p) ω :=
        (Real.exp_pos _).le
      simpa only [F, G] using (ENNReal.ofReal_mul hw).symm

private theorem gaussian_average_ae_integrable {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] (hξ : IsWhiteNoise l ξ P)
    {k : A → NoiseSpace l} (hk : Measurable k) {V : ℝ} (hV : ∀ a, ‖k a‖ ^ 2 ≤ V) :
    ∀ᵐ ω ∂P, Integrable (fun a => Real.exp (ξ (k a) ω)) Q := by
  let f (p : A × Ω) := Real.exp (ξ (k p.1) p.2)
  have hf : Measurable f := Real.continuous_exp.measurable.comp
    (hξ.measurable_uncurry.comp ((hk.comp measurable_fst).prodMk measurable_snd))
  have hb (a : A) : ‖∫ ω, ‖f (a, ω)‖ ∂P‖ ≤ Real.exp (V / 2) := by
    simp only [f, Real.norm_of_nonneg (Real.exp_pos _).le, hξ.integral_exp_eval]
    exact Real.exp_le_exp.mpr (by linarith only [hV a])
  have hi : Integrable f (Q.prod P) :=
    (integrable_prod_iff hf.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun a => hξ.integrable_exp_eval (k a),
        Integrable.of_bound (hf.norm.stronglyMeasurable.integral_prod_right'
          (ν := P)).aestronglyMeasurable (Real.exp (V / 2)) (Eventually.of_forall hb)⟩
  exact hi.prod_left_ae

private theorem gaussian_sub_ae_eq {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] (hξ : IsWhiteNoise l ξ P)
    {k : A → NoiseSpace l} (hk : Measurable k) (k₀ : NoiseSpace l) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂Q, ξ (k a) ω = ξ (k a - k₀) ω + ξ k₀ ω := by
  have hm₁ : Measurable (fun p : A × Ω => ξ (k p.1) p.2) :=
    hξ.measurable_uncurry.comp ((hk.comp measurable_fst).prodMk measurable_snd)
  have hm₂ : Measurable (fun p : A × Ω => ξ (k p.1 - k₀) p.2) :=
    hξ.measurable_uncurry.comp (((hk.comp measurable_fst).sub_const k₀).prodMk measurable_snd)
  have hm₃ : Measurable (fun p : A × Ω => ξ k₀ p.2) :=
    hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hm := measurableSet_eq_fun hm₁ (hm₂.add hm₃)
  have he (a : A) : ∀ᵐ ω ∂P, ξ (k a) ω = ξ (k a - k₀) ω + ξ k₀ ω := by
    filter_upwards [hξ.ae_eval_smul_add 1 (k a - k₀) k₀] with ω hω
    simpa only [one_smul, one_mul, sub_add_cancel] using hω
  exact (Measure.ae_ae_comm (μ := Q) (ν := P) hm).mp (Eventually.of_forall he)

private theorem exp_on_step_integrable {h : Height} {a : ℝ} {τ : ℝ} {x : Plane}
    (hb : ∀ y, h y - h x ≤ a) :
    Integrable (fun p : FlowStepParams => Real.exp (h (x + Real.sqrt τ • p.1) - h x)) flowStepLaw := by
  have hg : Continuous (fun p : FlowStepParams => h (x + Real.sqrt τ • p.1) - h x) :=
    (h.continuous.comp (continuous_const.add (continuous_fst.const_smul (Real.sqrt τ)))).sub continuous_const
  exact Integrable.of_bound (Real.continuous_exp.comp hg).aestronglyMeasurable (Real.exp a)
    (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (hb _))

/-- The probability law of the path in the short step, tilted only by the initial height. -/
@[expose] public noncomputable def flowStepTilt (τ : ℝ) (x : Plane) (h : Height) :
    Measure FlowStepParams :=
  flowStepLaw.tilted (fun p => h (x + Real.sqrt τ • p.1) - h x)

public theorem flowWeak_stepTilt_probability {h : Height} {a τ : ℝ} {x : Plane}
    (hb : ∀ y, h y - h x ≤ a) : IsProbabilityMeasure (flowStepTilt τ x h) :=
  isProbabilityMeasure_tilted (exp_on_step_integrable hb)

private theorem step_normalization (τ : ℝ) (x : Plane) (h : Height) (a : ℝ)
    (hb : ∀ y, |h y - h x| ≤ a) :
    let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
    A = (∫ p : FlowStepParams, Real.exp (h (x + Real.sqrt τ • p.1) - h x) ∂flowStepLaw) ∧
      Real.exp (-a) ≤ A := by
  dsimp only
  have hi := exp_on_step_integrable (τ := τ) (fun y => (abs_le.mp (hb y)).2)
  have hf : MeasurePreserving (Prod.fst : FlowStepParams → Plane) flowStepLaw (stdGaussian Plane) :=
    measurePreserving_fst
  have hm : Continuous (fun z : Plane => Real.exp (h (x + Real.sqrt τ • z) - h x)) :=
    Real.continuous_exp.comp ((h.continuous.comp (continuous_const.add
      (continuous_id.const_smul (Real.sqrt τ)))).sub continuous_const)
  have he : (∫ p : FlowStepParams, Real.exp (h (x + Real.sqrt τ • p.1) - h x) ∂flowStepLaw) =
      ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane := by
    rw [← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable).symm
  refine ⟨he.symm, ?_⟩
  rw [← he]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const (Real.exp (-a))) hi
      (fun p => Real.exp_le_exp.mpr (abs_le.mp (hb (x + Real.sqrt τ • p.1))).1)

/-- The tilt increases a nonnegative integrable test average by at most `exp (2a)`. -/
public theorem flowWeak_stepTilt_bound {h : Height} {a τ : ℝ} {x : Plane}
    (hb : ∀ y, |h y - h x| ≤ a) {f : FlowStepParams → ℝ} (hf : Integrable f flowStepLaw)
    (hn : ∀ p, 0 ≤ f p) :
    Integrable f (flowStepTilt τ x h) ∧
    (∫ p, f p ∂flowStepTilt τ x h) ≤ Real.exp (2 * a) * ∫ p, f p ∂flowStepLaw := by
  let g := fun p : FlowStepParams => h (x + Real.sqrt τ • p.1) - h x
  let A := ∫ p, Real.exp (g p) ∂flowStepLaw
  have hA : Real.exp (-a) ≤ A := by
    obtain ⟨he, h⟩ := step_normalization τ x h a hb
    exact h.trans_eq he
  have hAp := (Real.exp_pos _).trans_le hA
  have hg : Measurable g :=
    ((h.continuous.comp (continuous_const.add
      (continuous_fst.const_smul (Real.sqrt τ)))).sub continuous_const).measurable
  have hgm : Measurable (fun p => ENNReal.ofReal (Real.exp (g p) / A)) :=
    ((Real.continuous_exp.measurable.comp hg).div_const _).ennreal_ofReal
  have hle (p : FlowStepParams) : Real.exp (g p) / A ≤ Real.exp (2 * a) := by
    calc
      _ ≤ Real.exp a / Real.exp (-a) :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hb _)).2) hAp.le).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hA)
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hmul : Integrable (fun p => (Real.exp (g p) / A) * f p) flowStepLaw := by
    refine (hf.const_mul (Real.exp (2 * a))).mono'
      (((Real.continuous_exp.measurable.comp hg).div_const _).aestronglyMeasurable.mul hf.1)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn p))]
    exact mul_le_mul_of_nonneg_right (hle p) (hn p)
  change Integrable f (flowStepLaw.withDensity _) ∧ _
  refine ⟨(integrable_withDensity_iff_integrable_smul' hgm (Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)).2 ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hAp.le), smul_eq_mul] using hmul
  · rw [flowStepTilt, Measure.tilted, integral_withDensity_eq_integral_toReal_smul hgm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hAp.le), smul_eq_mul]
    exact integral_mono hmul (hf.const_mul _) (fun p => mul_le_mul_of_nonneg_right (hle p) (hn p))

/-- After subtracting the noise on the constant path, the Feynman–Kac logarithm splits into
the deterministic Gaussian heat average and a logarithmic Gaussian average. -/
public theorem flowWeak_evolve_step (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (h : Height) (x : Plane) {a V : ℝ} (hb : ∀ y, |h y - h x| ≤ a)
    (hV : ∀ p, ‖pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p) -
      pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x)‖ ^ 2 ≤ V) :
    let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
    let k := fun p => pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p)
    let k₀ := pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x)
    ∀ᵐ ω ∂P, evolve η d v ξ s (s + τ) h ω x - h x - ξ k₀ ω =
      Real.log A - pairPotential η d v 0 * τ / 2 +
        Real.log (∫ p, Real.exp (ξ (k p - k₀) ω) ∂flowStepTilt τ x h) := by
  dsimp only
  let J := Icc s (s + τ)
  let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
  let k := fun p => pathProfile η d v l J (flowStepPath s τ x p)
  let k₀ := pathProfile η d v l J (ContinuousMap.const ℝ x)
  let Q := flowStepTilt τ x h
  let g := fun p : FlowStepParams => h (x + Real.sqrt τ • p.1) - h x
  have hg : Measurable g :=
    ((h.continuous.comp (continuous_const.add
      (continuous_fst.const_smul (Real.sqrt τ)))).sub continuous_const).measurable
  have hprof : Continuous (pathProfile η d v l (Icc s (s + τ))) :=
    Profile.continuous_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top
  have hk : Measurable k := hprof.measurable.comp (flowWeak_measurable_stepPath s τ x)
  obtain ⟨hAe, hA⟩ := step_normalization τ x h a hb
  have hAp := (Real.exp_pos _).trans_le hA
  let : IsProbabilityMeasure Q := flowWeak_stepTilt_probability (fun y => (abs_le.mp (hb y)).2)
  filter_upwards [gaussian_average_ae_integrable (Q := Q) hξ (hk.sub_const k₀) hV,
    gaussian_sub_ae_eq (Q := flowStepLaw) hξ hk k₀] with ω hi hgauss
  let F (p : FlowStepParams) := Real.exp (ξ (k p - k₀) ω)
  let c := h x + ξ k₀ ω - pairPotential η d v 0 * τ / 2
  have hF : Measurable F := Real.continuous_exp.measurable.comp
    (hξ.measurable_uncurry.comp ((hk.sub_const k₀).prodMk measurable_const))
  have hpos : 0 < ∫ p, F p ∂Q := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
    rw [show Function.support F = univ from eq_univ_of_forall (fun p => (Real.exp_pos _).ne')]
    rw [measure_univ]
    exact zero_lt_one
  have hden : Measurable (fun p => ENNReal.ofReal (Real.exp (g p) / A)) :=
    ((Real.continuous_exp.measurable.comp hg).div_const _).ennreal_ofReal
  have htilt : (∫⁻ p, ENNReal.ofReal (F p) ∂Q) =
      ∫⁻ p, ENNReal.ofReal (Real.exp (g p) / A) * ENNReal.ofReal (F p) ∂flowStepLaw := by
    change (∫⁻ p, ENNReal.ofReal (F p) ∂flowStepLaw.tilted g) = _
    rw [Measure.tilted, ← hAe]
    exact lintegral_withDensity_eq_lintegral_mul _ hden hF.ennreal_ofReal
  have hmass :
      (∫⁻ p, ENNReal.ofReal (weight η d v ξ J (flowStepPath s τ x p) ω *
        Real.exp (h (x + Real.sqrt τ • p.1))) ∂flowStepLaw) =
      ENNReal.ofReal (A * Real.exp c) * ∫⁻ p, ENNReal.ofReal (F p) ∂Q := by
    rw [htilt]
    have hm : Measurable (fun p => ENNReal.ofReal (Real.exp (g p) / A) * ENNReal.ofReal (F p)) :=
      hden.mul hF.ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr_ae
    filter_upwards [hgauss] with p hp
    have htime : (volume J).toReal = τ := by
      rw [Real.volume_Icc, show s + τ - s = τ by ring, ENNReal.toReal_ofReal hτ.le]
    rw [show weight η d v ξ J (flowStepPath s τ x p) ω =
        Real.exp (ξ (k p) ω - pairPotential η d v 0 * τ / 2) by rw [weight, htime]]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hAp.le),
      ← ENNReal.ofReal_mul (mul_nonneg hAp.le (Real.exp_pos _).le)]
    congr 1
    rw [← Real.exp_add, hp]
    have hex : Real.exp (ξ (k p - k₀) ω + ξ k₀ ω - pairPotential η d v 0 * τ / 2 +
        h (x + Real.sqrt τ • p.1)) = Real.exp c * Real.exp (g p) * F p := by
      change _ = Real.exp c * Real.exp (g p) * Real.exp (ξ (k p - k₀) ω)
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [c, g]
      ring
    rw [hex]
    field_simp [hAp.ne']
  rw [lintegral_flow η hd hv hl hξ s hτ h x ω, hmass,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg hAp.le (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (by positivity), Real.log_mul
      (mul_pos hAp (Real.exp_pos _)).ne' hpos.ne', Real.log_mul hAp.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  dsimp only [c]
  ring

end KPZ.Foundations
