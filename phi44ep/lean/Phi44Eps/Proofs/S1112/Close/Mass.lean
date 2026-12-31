module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S1112.CutoffData.Transforms

/-!
# The masses for the close-points estimate

The estimate at paper line 4408 uses an upper bound for the mass of the
one-point displacement law. It follows directly from the covariance flow
at frequency zero (paper lines 4298–4299) and the moments at line 4275.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ClosePoints

local instance instCloseFixedShapeFinite (ε : ℝ) (n : ℕ) : IsFiniteMeasure (fixedShape ε n) := by
  unfold fixedShape
  infer_instance

local instance instCloseFixedCutShapeFinite (ε : ℝ) (n : ℕ) (r : ℝ) : IsFiniteMeasure (fixedCutShape ε n r) := by
  constructor
  rw [fixedCutShape, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Moments dominate the total mass of a positive measure. -/
theorem mass_le_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, 1 ≤ g x)
    (h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M) : μ.real univ ≤ M := by
  have h' : μ univ ≤ ENNReal.ofReal M := calc
    μ univ = ∫⁻ _ : X, 1 ∂μ := by simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := lintegral_mono fun x => by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hg x)
    _ ≤ _ := h
  exact ENNReal.toReal_le_of_le_ofReal hM h'

/-- The covariance at zero frequency scales as `r^α`, including the case
where the coefficient or the mass of the profile vanishes. -/
theorem cov_zero_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    measureFourier (fixedCutCov ε r) 0 = r ^ alphaExp ε * (fixedCutCov ε 1).real univ := by
  simp only [measureFourier, inner_zero_left, Real.cos_zero, integral_const, smul_eq_mul, mul_one,
    measureReal_def, fixedCutCov, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop : Measurable fun x : Space => r • x) MeasurableSet.univ,
    Measure.map_apply (by fun_prop : Measurable fun x : Space => (1 : ℝ) • x) MeasurableSet.univ,
    preimage_univ, ENNReal.toReal_mul, Real.one_rpow, mul_one]
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  ring

/-- At scale one the total mass of the trace in the covariance flow is
bounded by the mass of the fourth cumulant times the supremum of `Q_1`. -/
theorem trace_mass_bound {ε D : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 5)
    (hd : cutMass ε 1 ≤ D) :
    measureFourier (pairTrace ε 1 (fixedCutShape ε 2 1)) 0 ≤
      (2 * D * (4 * Real.pi) ^ (-(3 / 2) : ℝ)) * (fixedCutShape ε 2 1).real univ := by
  let : IsFiniteMeasure (fixedCutShape ε 2 1) := instCloseFixedCutShapeFinite ε 2 1
  have hα : 0 ≤ alphaExp ε ∧ alphaExp ε ≤ 2 := by
    unfold alphaExp
    constructor <;> linarith
  have hd0 := InsertionMass.cutMass_nonneg ⟨hε, hε'⟩ one_pos
  have hD := hd0.trans hd
  have hk : Continuous (cutDensity ε 1) := by
    unfold cutDensity spaceHeatKernel
    fun_prop
  have h0 (x : Space) : 0 ≤ cutDensity ε 1 x :=
    mul_nonneg (mul_nonneg hα.1 hd0) (spaceHeatKernel_nonneg 1 x)
  have hb (x : Space) : cutDensity ε 1 x ≤ 2 * D * (4 * Real.pi) ^ (-(3 / 2) : ℝ) := by
    have he : Real.exp (-(‖x‖ ^ 2 / (4 * 1 ^ 2))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    unfold cutDensity spaceHeatKernel
    rw [one_pow, mul_one]
    calc _ ≤ (alphaExp ε * cutMass ε 1) * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * 1) := by
            gcongr
            · exact mul_nonneg hα.1 hd0
            · simpa only [one_pow] using he
      _ ≤ _ := by
        rw [mul_one]
        gcongr
        exact hα.2
  rw [CutoffData.measureFourier_pairTrace, configFourier,
    CutoffData.integral_configTrace hk h0 _ (by fun_prop)]
  simp only [neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.sum_univ_two, inner_zero_left, add_zero, Real.cos_zero, mul_one]
  have hi : Integrable (fun z : Fin 4 → Space => cutDensity ε 1 (z (Fin.natAdd 2 (0 : Fin 2)) - z (Fin.natAdd 2 (1 : Fin 2)))) (fixedCutShape ε 2 1) :=
    Integrable.of_bound (hk.comp (by fun_prop)).aestronglyMeasurable _ (.of_forall fun z => by
      rw [Real.norm_of_nonneg (h0 _)]; exact hb _)
  exact (integral_mono hi (integrable_const _) fun z => hb _).trans_eq (by simp [mul_comm])

/-- The coefficient of an unaffected point in the flow is at most
`α + O(ε)`. This proof does not require the lower bound on `y_*`. -/
theorem exists_displacement_mass_upper (hFlow : CutoffFixedPointData.partFlow.Stmt)
    (hMoments : CutoffFixedPointData.partMoments.Stmt) :
    ∃ B ε₀ : ℝ, 0 ≤ B ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      alphaExp ε * cutMass ε 1 * (fixedCutCov ε 1).real univ ≤ alphaExp ε + B * ε := by
  obtain ⟨εF, hεF, HF⟩ := hFlow
  obtain ⟨C, εM, hεM, HM⟩ := hMoments
  obtain ⟨d, hd, D, HD⟩ := InsertionMass.exists_cutMass_bounds (R₀ := 1) le_rfl
  have hD : 0 ≤ D := hd.le.trans ((HD 0 ⟨le_rfl, by norm_num⟩).1.trans (HD 0 ⟨le_rfl, by norm_num⟩).2)
  let K := 2 * D * (4 * Real.pi) ^ (-(3 / 2) : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨D * K * |C| / 2, min (min εF εM) (1 / 5), by positivity, by positivity, ?_⟩
  intro ε hε hlt
  have eF := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have eM := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e5 := hlt.trans_le (min_le_right _ _)
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  have hdε := HD ε ⟨hε.le, e5.le⟩
  let M := (fixedCutCov ε 1).real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hder := (((Real.hasDerivAt_rpow_const (p := alphaExp ε) (Or.inl one_ne_zero)).mul_const M)).congr_of_eventuallyEq
    ((eventually_gt_nhds one_pos).mono fun r hr => cov_zero_scale ε hr)
  have hflow := (HF ε hε eF 1 one_pos).1 0
  simp [cutDensityFourier, measureFourier] at hder hflow
  have heq : alphaExp ε * M = alphaExp ε * cutMass ε 1 * M ^ 2 -
      1 / 2 * measureFourier (pairTrace ε 1 (fixedCutShape ε 2 1)) 0 := by
    simpa [M, measureFourier] using hder.unique hflow
  let : IsFiniteMeasure (fixedCutShape ε 2 1) := instCloseFixedCutShapeFinite ε 2 1
  have hmass := (HM ε hε eM).2 2 (Or.inl rfl)
  have hmass' : (fixedCutShape ε 2 1).real univ ≤ |C| * ε := by
    refine mass_le_of_moment (by positivity) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (hmass.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    simpa using mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
  have hb : measureFourier (pairTrace ε 1 (fixedCutShape ε 2 1)) 0 ≤ K * (|C| * ε) :=
    (trace_mass_bound hε.le e5.le hdε.2).trans (mul_le_mul_of_nonneg_left hmass' hK)
  by_cases ha : alphaExp ε * cutMass ε 1 * M ≤ alphaExp ε
  · exact ha.trans (le_add_of_nonneg_right (by positivity))
  · have hm : 1 ≤ cutMass ε 1 * M := by
      by_contra! h
      apply ha
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left h.le hα.le
    have hm' : 1 ≤ D * M := hm.trans (mul_le_mul_of_nonneg_right hdε.2 hM)
    have hp : 0 ≤ alphaExp ε * cutMass ε 1 * M - alphaExp ε := sub_nonneg.mpr (le_of_not_ge ha)
    have h₁ := mul_le_mul_of_nonneg_right hm' hp
    have h₂ : M * (alphaExp ε * cutMass ε 1 * M - alphaExp ε) ≤ K * (|C| * ε) / 2 := by nlinarith only [heq, hb]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hD
    nlinarith only [h₁, h₃]

end Phi44Eps.Proofs.ClosePoints
