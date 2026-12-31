module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Energy
public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Grad.ResidualPoincare.Spin
public import SigmaModel.Proofs.Stiff.Taylor.Geometry
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Second moments and Poincare under the compact residual law, P2:L3592–3602, L5508–5511
Target: `TiltGrowthVariance`.

The tail of the coordinates under the approximating laws gives the second moments of the spins
under the compact law, and the residual Poincare inequality bounds the variance of the test.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad MeasureTheory Filter Set
open scoped Topology

/-- A Gaussian tail bounds the second moment. -/
theorem lintegral_sq_le_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ u, 0 ≤ u → μ {ω | u < X ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal (C / c) := by
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun ω => sq_nonneg _)
    (hX.pow_const 2).aemeasurable]
  have hle : ∀ t ∈ Ioi (0 : ℝ), μ {ω | t < X ω ^ 2} ≤
      ENNReal.ofReal (C * Real.exp (-c * t)) := by
    intro t ht
    have ht0 : 0 ≤ t := (le_of_lt ht)
    have hs : {ω | t < X ω ^ 2} = {ω | Real.sqrt t < X ω} := by
      ext ω
      exact (Real.sqrt_lt ht0 (h0 ω)).symm
    have := h (Real.sqrt t) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ht0] at this
    rwa [hs]
  refine (setLIntegral_mono' measurableSet_Ioi hle).trans ?_
  have hi : IntegrableOn (fun t => C * Real.exp (-c * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun t => mul_nonneg hC (Real.exp_nonneg _)), integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -c < 0)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_zero, Real.exp_zero]
  field_simp

variable {g : Grid} {d : ℕ}

/-- The data of one coarse field at which the compact residual law is studied. -/
structure FieldFrame (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) :
    Prop where
  frame : Stiff.IsFrame (W.pred V) E
  tau_pos : 0 < W.tests.τ
  tau_lt : W.tests.τ < 1

/-- The truncated spin chart is Lipschitz in the site coordinates. -/
theorem exists_spin_lipschitz (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Grid) (W : ConditionalData g d) (V : Config g.Y (d+1))
      (E : Frame d g.X), W.trunc = χ → FieldFrame W V E →
      ∀ (z z' : EuclidCoords g.X d) (x : g.X),
      ‖W.q V E z x - W.q V E z' x‖ ≤ K * ‖euclidSite z x - euclidSite z' x‖ := by
  obtain ⟨K, hK, h⟩ := GradResidualPoincare.exists_spin_derivative (d := d) χ
  refine ⟨K, hK, fun g W V E hχ hF z z' x => ?_⟩
  obtain ⟨hT, ⟨e, he⟩, hperp⟩ := hF.frame x
  have hperp' : ∀ a, inner ℝ (W.pred V x) (e a) = 0 := fun a => by
    rw [← he]
    exact hperp a
  set f : Amb d → Amb (d+1) := fun y => spinAt (W.pred V x) e (cutCoord χ W.tests.τ y) with hf
  have hq : ∀ w : EuclidCoords g.X d, W.q V E w x = f (euclidSite w x) := by
    intro w
    change spinAt (W.pred V x) (E x) (cutCoord W.trunc W.tests.τ (euclidSite w x)) = _
    rw [he, hχ]
  have hd : ∀ y : Amb d, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ K := by
    intro y
    obtain ⟨A, hA, hb⟩ := h W.tests.τ hF.tau_pos hF.tau_lt _ e hT hperp' y
    refine ⟨hA.differentiableAt, ?_⟩
    rw [hA.fderiv]
    exact A.opNorm_le_bound hK.le fun v => (hb v).2
  rw [hq z, hq z']
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hd y).1) (fun y _ => (hd y).2)
    convex_univ (mem_univ _) (mem_univ _)

/-- The spins at vanishing coordinates are the predictions. -/
theorem q_zero (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (W.pred V) E) (x : g.X) :
    W.q V E 0 x = W.pred V x := by
  obtain ⟨-, ⟨e, he⟩, -⟩ := hE x
  have h1 : euclidSite (0 : EuclidCoords g.X d) x = 0 := rfl
  change spinAt (W.pred V x) (E x) (cutCoord W.trunc W.tests.τ (euclidSite 0 x)) = _
  simp [h1, cutCoord, spinAt, he]

/-- Second moments of the spins about the spins at the minimiser, from the wall limit. -/
theorem integral_spin_sq_le (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hunit : ∀ z x, ‖W.q V E z x‖ = 1) (ν : Measure (Config g.X (d+1))) [IsFiniteMeasure ν]
    (hlim : ∀ H : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ) →
      Tendsto (fun m => ∫ z, normalizedExtension H (W.q V E z) ∂euclidLaw W.b (W.WM V E m))
        atTop (𝓝 (∫ q, H q ∂ν)))
    (zstar : EuclidCoords g.X d) (K CL c : ℝ) (hCL : 0 ≤ CL) (hc : 0 < c)
    (hLip : ∀ (z z' : EuclidCoords g.X d) (x : g.X),
      ‖W.q V E z x - W.q V E z' x‖ ≤ K * ‖euclidSite z x - euclidSite z' x‖)
    (htail : ∀ᶠ m in atTop, ∀ (x : g.X) (u : ℝ), 0 ≤ u →
      euclidLaw W.b (W.WM V E m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-c * u ^ 2)))
    (x : g.X) :
    ∫ q, ‖(q x : Amb (d+1)) - W.q V E zstar x‖ ^ 2 ∂ν ≤ K ^ 2 * (CL / c) := by
  set a := W.q V E zstar x with ha
  set H : Config g.X (d+1) → ℝ := fun q => ‖(q x : Amb (d+1)) - a‖ ^ 2 with hH
  have hHs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ) := by
    intro v hv
    have hnz : ∀ y, v y ≠ 0 := hv.1
    have hU : IsOpen (ambientChart (Set.univ : Set (Config g.X (d+1)))) :=
      CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
    have hev : normalizedExtension H =ᶠ[𝓝 v] fun w => ‖hat (w x) - a‖ ^ 2 := by
      filter_upwards [hU.mem_nhds hv] with w hw
      unfold normalizedExtension
      rw [dite_eq_left hw.1]
      rfl
    exact (((GradResidualPoincare.contDiffAt_hat_apply hnz x).sub contDiffAt_const).norm_sq
      ℝ |>.congr_of_eventuallyEq hev).contDiffWithinAt
  refine le_of_tendsto (hlim H hHs) ?_
  filter_upwards [htail] with m hm
  have hval : ∀ z, normalizedExtension H (W.q V E z) = ‖W.q V E z x - a‖ ^ 2 := by
    intro z
    let q : Config g.X (d+1) := fun y => ⟨W.q V E z y, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hunit z y⟩
    exact CompactLocalCentres.normalizedExtension_coe H q
  set μ := euclidLaw W.b (W.WM V E m) with hμ
  set X : EuclidCoords g.X d → ℝ := fun z => ‖euclidSite (z - zstar) x‖ with hX
  have hXm : Measurable X := by
    have hc : Continuous X := by
      have he : Continuous fun z : EuclidCoords g.X d => euclidSite (z - zstar) x := by
        unfold euclidSite
        fun_prop
      exact he.norm
    exact hc.measurable
  have h2 := lintegral_sq_le_of_tail μ X hXm (fun z => norm_nonneg _) CL c hCL hc (hm x)
  simp only [hval]
  have hsite : ∀ z : EuclidCoords g.X d,
      euclidSite (z - zstar) x = euclidSite z x - euclidSite zstar x := fun z => rfl
  have hpt : ∀ z, ‖W.q V E z x - a‖ ^ 2 ≤ K ^ 2 * X z ^ 2 := by
    intro z
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [hX, hsite]
    exact hLip z zstar x
  have h3 : ∫⁻ z, ENNReal.ofReal (‖W.q V E z x - a‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (K ^ 2 * (CL / c)) := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)).trans ?_
    simp only [ENNReal.ofReal_mul (sq_nonneg K)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right h2 _
  by_cases hi : Integrable (fun z => ‖W.q V E z x - a‖ ^ 2) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => sq_nonneg _)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) (div_nonneg hCL hc.le))).mp h3
  · rw [integral_undef hi]
    exact mul_nonneg (sq_nonneg _) (div_nonneg hCL hc.le)

/-- The real variance form of the residual Poincare inequality. -/
theorem variance_le_of_poincare {R n : ℕ} [NeZero R] (ν : Measure (Config (Site R R) n))
    [IsProbabilityMeasure ν] (τ K : ℝ) (F : Config (Site R R) n → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    (hP : ∀ G : Config (Site R R) n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart τ)) →
      varL2 ν G ≤ K * ∫ q, ∑ x, complexSiteSq G q x ∂ν) :
    ∫ q, (F q - ∫ q', F q' ∂ν) ^ 2 ∂ν ≤ K * ∫ q, ∑ x, siteDerivativeSq F q x ∂ν := by
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q => (F q : ℂ))
      (ambientChart (chart τ)) := by
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hF).congr fun v _ => ?_
    unfold normalizedExtension
    by_cases h : ∀ x, v x ≠ 0
    · rw [dite_eq_left h, Function.comp_apply, dite_eq_left h]
      rfl
    · rw [dite_eq_right h, Function.comp_apply, dite_eq_right h, map_zero]
  have h := hP _ hG
  have h1 : varL2 ν (fun q => (F q : ℂ)) = ∫ q, (F q - ∫ q', F q' ∂ν) ^ 2 ∂ν := by
    unfold varL2
    rw [integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ q x, complexSiteSq (fun q => (F q : ℂ)) q x = siteDerivativeSq F q x := by
    intro q x
    have h0 : normalizedExtension (fun _ : Config (Site R R) n => (0 : ℝ)) = fun _ => 0 := by
      funext v
      unfold normalizedExtension
      split <;> rfl
    have h3 : siteDerivativeSq (fun _ : Config (Site R R) n => (0 : ℝ)) q x = 0 := by
      unfold siteDerivativeSq derivative
      rw [h0]
      simp
    unfold complexSiteSq
    simp only [Complex.ofReal_re, Complex.ofReal_im, h3, add_zero]
  simp only [h2] at h
  rwa [h1] at h

end SigmaModel.TiltGrowthVariance
