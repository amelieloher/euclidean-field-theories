module

public import KPZ.Defs.Bridge
public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Flow.Weak.Gaussian
import KPZ.Proofs.Foundations.Flow.Weak.Profile
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The short free path with prescribed terminal position

Mix the start of the bridge in Section 8.2 using the heat density.
The bridge displacement at each time has a second moment of order the step length.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations

/-- The free path is parametrized by its Gaussian displacement and its centered bridge. -/
public abbrev FlowStepParams := Plane × C(unitInterval, Plane)

/-- Joint law of the independent parameters. -/
@[expose] public noncomputable def flowStepLaw : Measure FlowStepParams :=
  (stdGaussian Plane).prod KPZ.stdBridge

/-- The path ending at `x` over the interval `[s,s+τ]`. -/
@[expose] public noncomputable def flowStepPath (s τ : ℝ) (x : Plane) (p : FlowStepParams) : Path :=
  bridgePath s (s + τ) (x + Real.sqrt τ • p.1) x p.2

public instance : IsProbabilityMeasure flowStepLaw := by
  unfold flowStepLaw
  infer_instance

/-- The parameter-to-path map is measurable. -/
public theorem flowWeak_measurable_stepPath (s τ : ℝ) (x : Plane) :
    Measurable (flowStepPath s τ x) := by
  have hc : Continuous (fun z : Plane => Real.sqrt τ • z) :=
    continuous_id.const_smul (Real.sqrt τ)
  have ha : Measurable (fun p : FlowStepParams => x + Real.sqrt τ • p.1) :=
    (continuous_const.add (hc.comp continuous_fst)).measurable
  exact (Measurability.measurable_bridgePath s (s + τ)).comp
    (f := fun p : FlowStepParams => ((x + Real.sqrt τ • p.1, x), p.2))
    ((ha.prodMk measurable_const).prodMk measurable_snd)

private theorem step_path_displacement_eq (s τ q : ℝ) (x : Plane) (p : FlowStepParams) :
    let θ := projIcc 0 1 zero_le_one ((q - s) / (s + τ - s))
    flowStepPath s τ x p q - x =
      ((1 - (θ : ℝ)) * Real.sqrt τ) • p.1 + Real.sqrt τ • p.2 θ := by
  dsimp only [flowStepPath, bridgePath, ContinuousMap.coe_mk]
  rw [show s + τ - s = τ by ring]
  simp only [sub_smul, one_smul, mul_smul, sub_add_cancel_left, smul_neg]
  abel

private theorem norm_sq_add_le (a b : Plane) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]

private theorem step_displacement_bound (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : Plane) :
    ∀ q : ℝ, Integrable (fun p => ‖flowStepPath s τ x p q - x‖ ^ 2) flowStepLaw ∧
      (∫ p, ‖flowStepPath s τ x p q - x‖ ^ 2 ∂flowStepLaw) ≤ 8 * τ := by
  intro q
  let θ := projIcc 0 1 zero_le_one ((q - s) / (s + τ - s))
  let a (p : FlowStepParams) := ‖flowStepPath s τ x p q - x‖ ^ 2
  let b₁ (p : FlowStepParams) := ‖p.1‖ ^ 2
  let b₂ (p : FlowStepParams) := ‖p.2 θ‖ ^ 2
  have hb₁ : Integrable b₁ flowStepLaw :=
    measurePreserving_fst.integrable_comp_of_integrable (flowWeak_gaussian_moment 2)
  have hb₂ : Integrable b₂ flowStepLaw :=
    measurePreserving_snd.integrable_comp_of_integrable (flowWeak_bridge_norm_sq θ).1
  have hf : MeasurePreserving (Prod.fst : FlowStepParams → Plane) flowStepLaw
      (stdGaussian Plane) := measurePreserving_fst
  have hg : MeasurePreserving (Prod.snd : FlowStepParams → C(unitInterval, Plane)) flowStepLaw
      KPZ.stdBridge := measurePreserving_snd
  have hie₁ : (∫ p, b₁ p ∂flowStepLaw) = 2 := by
    calc
      _ = ∫ z : Plane, ‖z‖ ^ 2 ∂(flowStepLaw.map Prod.fst) :=
        (integral_map hf.measurable.aemeasurable
          ((continuous_norm.pow 2).aestronglyMeasurable)).symm
      _ = 2 := hf.map_eq ▸ flowWeak_gaussian_norm_sq
  have hie₂ : (∫ p, b₂ p ∂flowStepLaw) ≤ 2 := by
    calc
      _ = ∫ b : C(unitInterval, Plane), ‖b θ‖ ^ 2 ∂(flowStepLaw.map Prod.snd) :=
        (integral_map hg.measurable.aemeasurable
          (((continuous_eval_const θ).norm.pow 2).aestronglyMeasurable)).symm
      _ ≤ 2 := hg.map_eq ▸ (flowWeak_bridge_norm_sq θ).2
  have hle (p : FlowStepParams) : a p ≤ (2 * τ) * b₁ p + (2 * τ) * b₂ p := by
    dsimp only [a, b₁, b₂]
    rw [step_path_displacement_eq]
    have hθ : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr θ.property.2
    have hθ' : 1 - (θ : ℝ) ≤ 1 := sub_le_self _ θ.property.1
    have ht : 0 ≤ (1 - (θ : ℝ)) * Real.sqrt τ := mul_nonneg hθ (Real.sqrt_nonneg _)
    have hsq : ((1 - (θ : ℝ)) * Real.sqrt τ) ^ 2 ≤ τ :=
      (pow_le_pow_left₀ ht (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hθ' (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt hτ)
    refine (norm_sq_add_le _ _).trans ?_
    change 2 * ‖((1 - (θ : ℝ)) * Real.sqrt τ) • p.1‖ ^ 2 +
      2 * ‖Real.sqrt τ • p.2 θ‖ ^ 2 ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [mul_pow, Real.sq_sqrt hτ]
    rw [mul_pow, Real.sq_sqrt hτ] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖p.1‖)
    linarith only [hmul]
  have hpm : Measurable (fun p => flowStepPath s τ x p q) :=
    (ContinuousMap.measurable_eval q).comp (flowWeak_measurable_stepPath s τ x)
  have hman : Measurable a := ((hpm.sub_const x).norm).pow_const _
  have hbi := (hb₁.const_mul (2 * τ)).add (hb₂.const_mul (2 * τ))
  have hai : Integrable a flowStepLaw :=
    hbi.mono' hman.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ a p from sq_nonneg _), Pi.add_apply]
      exact hle p)
  refine ⟨hai, (integral_mono hai hbi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hb₁.const_mul _) (hb₂.const_mul _), integral_const_mul, integral_const_mul, hie₁]
  linarith only [mul_le_mul_of_nonneg_left hie₂ (show 0 ≤ 2 * τ by positivity)]

private theorem step_displacement_time_bound (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : Plane) :
    let A := fun p => ∫ q in Icc s (s + τ), ‖flowStepPath s τ x p q - x‖ ^ 2
    Integrable A flowStepLaw ∧ (∫ p, A p ∂flowStepLaw) ≤ 8 * τ ^ 2 := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc s (s + τ))
  let f (z : ℝ × FlowStepParams) := ‖flowStepPath s τ x z.2 z.1 - x‖ ^ 2
  have hp : Measurable (fun z : ℝ × FlowStepParams => flowStepPath s τ x z.2 z.1) :=
    continuous_eval.measurable.comp
      (f := fun z : ℝ × FlowStepParams => (flowStepPath s τ x z.2, z.1))
      (((flowWeak_measurable_stepPath s τ x).comp measurable_snd).prodMk measurable_fst)
  have hf : Measurable f := ((hp.sub_const x).norm).pow_const _
  have hib : Integrable (fun q => ∫ p, f (q, p) ∂flowStepLaw) μ := by
    apply Integrable.of_bound (hf.stronglyMeasurable.integral_prod_right'
      (ν := flowStepLaw)).aestronglyMeasurable (8 * τ)
    exact Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      exact (step_displacement_bound s hτ x q).2
  have hi : Integrable f (μ.prod flowStepLaw) :=
    (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨
      Eventually.of_forall (fun q => (step_displacement_bound s hτ x q).1),
      by simpa only [f, Real.norm_of_nonneg (sq_nonneg _)] using hib⟩
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ p, ∫ q, f (q, p) ∂μ ∂flowStepLaw) ≤ _
  rw [← integral_prod_symm f hi, integral_prod f hi]
  refine (integral_mono hib (integrable_const _) (fun q => (step_displacement_bound s hτ x q).2)).trans_eq ?_
  rw [integral_const, Measure.real]
  change ((volume.restrict (Icc s (s + τ))) univ).toReal • (8 * τ) = _
  rw [Measure.restrict_apply_univ, Real.volume_Icc,
    show s + τ - s = τ by ring, ENNReal.toReal_ofReal hτ, smul_eq_mul]
  ring

/-- The shifted noise test of a short bridge step has mean squared norm of order `τ²`. -/
public theorem flowWeak_step_profile_moment (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) :
    ∃ B V : ℝ, 0 ≤ B ∧ 0 ≤ V ∧ ∀ (s τ : ℝ), 0 < τ → τ ≤ 1 → ∀ x : Plane,
      let k := fun p => pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p) -
        pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x)
      Measurable k ∧ (∀ p, ‖k p‖ ^ 2 ≤ V) ∧ Integrable (fun p => ‖k p‖ ^ 2) flowStepLaw ∧
        (∫ p, ‖k p‖ ^ 2 ∂flowStepLaw) ≤ B * τ ^ 2 := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨B, hB, hdiff⟩ := flowWeak_profile_diff_bound η hd hv hl hlt
  let w := pairPotential η d v 0
  have hw : 0 ≤ w := by
    have he := flowWeak_profile_norm_sq η hd hv hdl (s := 0) (t := 1) zero_le_one
      (ContinuousMap.const ℝ (0 : Plane))
    rw [sub_zero, one_mul] at he
    change 0 ≤ pairPotential η d v 0
    rw [← he]
    positivity
  refine ⟨8 * B, 4 * w, by positivity, by positivity, fun s τ hτ hτ₁ x => ?_⟩
  dsimp only
  let k := fun p => pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p) -
    pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x)
  let A := fun p => ∫ q in Icc s (s + τ), ‖flowStepPath s τ x p q - x‖ ^ 2
  have hprofile : Continuous (pathProfile η d v l (Icc s (s + τ))) :=
    Profile.continuous_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top
  have hmk : Measurable k :=
    (hprofile.measurable.comp (flowWeak_measurable_stepPath s τ x)).sub_const _
  have hle (p : FlowStepParams) : ‖k p‖ ^ 2 ≤ B * A p :=
    hdiff s (s + τ) (flowStepPath s τ x p) (ContinuousMap.const ℝ x)
  have hAi := (step_displacement_time_bound s hτ.le x).1
  have hki : Integrable (fun p => ‖k p‖ ^ 2) flowStepLaw :=
    (hAi.const_mul B).mono' ((hmk.norm.pow_const _).aestronglyMeasurable)
      (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle p)
  refine ⟨hmk, fun p => ?_, hki, ?_⟩
  · have hs : s ≤ s + τ := le_add_of_nonneg_right hτ.le
    have hnorm (X : Path) : ‖pathProfile η d v l (Icc s (s + τ)) X‖ ^ 2 = τ * w := by
      rw [flowWeak_profile_norm_sq η hd hv hdl hs, show s + τ - s = τ by ring]
    have hk := norm_sub_le (pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p))
      (pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x))
    have h := pow_le_pow_left₀ (norm_nonneg _) hk 2
    change ‖k p‖ ^ 2 ≤ _ at h
    have hab := sq_nonneg (‖pathProfile η d v l (Icc s (s + τ)) (flowStepPath s τ x p)‖ -
      ‖pathProfile η d v l (Icc s (s + τ)) (ContinuousMap.const ℝ x)‖)
    nlinarith only [h, hab, hnorm (flowStepPath s τ x p), hnorm (ContinuousMap.const ℝ x),
      mul_le_mul_of_nonneg_right hτ₁ hw]
  · have hi := integral_mono hki (hAi.const_mul B) hle
    rw [integral_const_mul] at hi
    refine hi.trans ?_
    calc
      _ ≤ B * (8 * τ ^ 2) :=
        mul_le_mul_of_nonneg_left (step_displacement_time_bound s hτ.le x).2 hB
      _ = _ := by ring

end KPZ.Foundations
