module

public import SigmaModel.Statements.Del.RefinementPieces
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Averages against a mollifier
General facts about y ↦ ∫ ρ x • f (y − g • x) for `Del.SmoothMollifier ρ`, used for
`DelSampleMollification.Stmt` (P2:L4461–4474).
-/

@[expose] public section

namespace SigmaModel.DelSampleMollification

open Del MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : E2 → ℝ} {g : ℝ}

theorem mollifier_compactSupport (hρ : SmoothMollifier ρ) : HasCompactSupport ρ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 1) fun x hx => ?_
  refine hρ.2.2.1 x ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

theorem mollifier_integrable (hρ : SmoothMollifier ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport (mollifier_compactSupport hρ)

theorem integrable_mollifier_smul (hρ : SmoothMollifier ρ) {F : E2 → E}
    (hF : AEStronglyMeasurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    Integrable fun x => ρ x • F x :=
  (mollifier_integrable hρ).smul_of_top_left
    (memLp_top_of_bound hF C (Filter.Eventually.of_forall hC))

/-- The average is bounded by a bound on the unit ball. -/
theorem norm_average_le (hρ : SmoothMollifier ρ) {F : E2 → E} {B : ℝ}
    (h : ∀ᵐ x : E2, ‖x‖ < 1 → ‖F x‖ ≤ B) : ‖∫ x, ρ x • F x‖ ≤ B := by
  have e : ∫ x, ρ x * B = B := by rw [integral_mul_const, hρ.2.2.2, one_mul]
  refine (norm_integral_le_of_norm_le ((mollifier_integrable hρ).mul_const B) ?_).trans_eq e
  filter_upwards [h] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hρ.2.1 x)]
  by_cases h1 : ‖x‖ < 1
  · exact mul_le_mul_of_nonneg_left (hx h1) (hρ.2.1 x)
  · rw [hρ.2.2.1 x (not_lt.mp h1), zero_mul, zero_mul]

theorem norm_average_sub_le [CompleteSpace E] (hρ : SmoothMollifier ρ) {F : E2 → E}
    (hF : AEStronglyMeasurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {v : E} {B : ℝ}
    (h : ∀ᵐ x : E2, ‖x‖ < 1 → ‖F x - v‖ ≤ B) : ‖(∫ x, ρ x • F x) - v‖ ≤ B := by
  have e : (∫ x, ρ x • F x) - v = ∫ x, ρ x • (F x - v) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_mollifier_smul hρ hF hC)
      ((mollifier_integrable hρ).smul_const v), integral_smul_const, hρ.2.2.2, one_smul]
  rw [e]
  exact norm_average_le hρ h

/-- Jensen's inequality for the square of the norm. -/
theorem sq_norm_average_le (hρ : SmoothMollifier ρ) {F : E2 → E}
    (hF : AEStronglyMeasurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖∫ x, ρ x • F x‖^2 ≤ ∫ x, ρ x * ‖F x‖^2 := by
  have i1 : Integrable fun x => ρ x * ‖F x‖ :=
    integrable_mollifier_smul hρ hF.norm (C := C) (by simpa using hC)
  have i2 : Integrable fun x => ρ x * ‖F x‖^2 := by
    refine integrable_mollifier_smul hρ (hF.norm.pow 2) (C := C^2) fun x => ?_
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  set c := ∫ x, ρ x * ‖F x‖ with hc
  have h1 : ‖∫ x, ρ x • F x‖ ≤ c := by
    refine norm_integral_le_of_norm_le i1 (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ.2.1 x)]
  have h2 : 0 ≤ ∫ x, ρ x * (‖F x‖-c)^2 :=
    integral_nonneg fun x => mul_nonneg (hρ.2.1 x) (sq_nonneg _)
  have h3 : ∫ x, ρ x * (‖F x‖-c)^2 = (∫ x, ρ x * ‖F x‖^2) - c^2 := by
    have e : (fun x => ρ x * (‖F x‖-c)^2) =
        fun x => (ρ x * ‖F x‖^2 - (2*c)*(ρ x * ‖F x‖)) + c^2 * ρ x := by
      funext x; ring
    have i3 := i1.const_mul (2*c)
    have i4 := (mollifier_integrable hρ).const_mul (c^2)
    rw [e, integral_add (f := fun x => ρ x * ‖F x‖^2 - (2*c)*(ρ x * ‖F x‖)) (i2.sub i3) i4,
      integral_sub i2 i3, integral_const_mul, integral_const_mul, ← hc, hρ.2.2.2]
    ring
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- A uniform square integral bound passes to the average. -/
theorem setIntegral_sq_norm_average_le (hρ : SmoothMollifier ρ) {F : E2 → E2 → E}
    (hF : StronglyMeasurable (Function.uncurry F)) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C)
    {S : Set E2} (hS : volume S ≠ ⊤) {B : ℝ}
    (hB : ∀ x : E2, ‖x‖ < 1 → ∫ y in S, ‖F x y‖^2 ≤ B) :
    ∫ y in S, ‖∫ x, ρ x • F x y‖^2 ≤ B := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hsm : StronglyMeasurable fun p : E2 × E2 => ρ p.1 * ‖F p.1 p.2‖^2 :=
    (hρ.1.continuous.comp continuous_fst).stronglyMeasurable.mul (hF.norm.pow 2)
  have hi : Integrable (fun p : E2 × E2 => ρ p.1 * ‖F p.1 p.2‖^2)
      (volume.prod (volume.restrict S)) := by
    refine ((mollifier_integrable hρ).mul_prod (integrable_const (C^2))).mono'
      hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (hρ.2.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC _ _) 2) (hρ.2.1 _)
  have h1 : ∫ y in S, ‖∫ x, ρ x • F x y‖^2 ≤ ∫ y in S, ∫ x, ρ x * ‖F x y‖^2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
      hi.integral_prod_right (Filter.Eventually.of_forall fun y => ?_)
    exact sq_norm_average_le hρ
      (hF.comp_measurable measurable_prodMk_right).aestronglyMeasurable (fun x => hC x y)
  refine h1.trans ?_
  rw [← integral_integral_swap (f := fun x y => ρ x * ‖F x y‖^2) hi]
  have e : ∫ x, ρ x * B = B := by rw [integral_mul_const, hρ.2.2.2, one_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    integral_nonneg fun y => mul_nonneg (hρ.2.1 x) (sq_nonneg _))
    ((mollifier_integrable hρ).mul_const B) (Filter.Eventually.of_forall fun x => ?_)).trans_eq e
  change ∫ y in S, ρ x * ‖F x y‖^2 ≤ ρ x * B
  rw [integral_const_mul]
  by_cases hx : ‖x‖ < 1
  · exact mul_le_mul_of_nonneg_left (hB x hx) (hρ.2.1 x)
  · rw [hρ.2.2.1 x (not_lt.mp hx), zero_mul, zero_mul]

/-- The average of f over the disk of radius g. -/
noncomputable def average (ρ : E2 → ℝ) (g : ℝ) (f : E2 → E) (y : E2) : E := ∫ x, ρ x • f (y - g • x)

theorem quasiMeasurePreserving_shift (hg : g ≠ 0) (y : E2) :
    Measure.QuasiMeasurePreserving (fun x : E2 => y - g • x) volume volume := by
  have h1 : Measure.QuasiMeasurePreserving (fun x : E2 => g • x) volume volume := by
    refine ⟨measurable_const_smul g, ?_⟩
    rw [Measure.map_addHaar_smul volume hg]
    exact Measure.smul_absolutelyContinuous
  exact (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.comp h1

theorem hasFDerivAt_average [CompleteSpace E] [FiniteDimensional ℝ E] (hρ : SmoothMollifier ρ)
    (hg : g ≠ 0) {f : E2 → E} {K : NNReal} (hf : LipschitzWith K f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (y : E2) :
    HasFDerivAt (average ρ g f) (∫ x, ρ x • fderiv ℝ f (y - g • x)) y := by
  have hc : ∀ z : E2, Continuous fun x : E2 => f (z - g • x) := fun z =>
    hf.continuous.comp (continuous_const.sub (continuous_id.const_smul g))
  have hm : AEStronglyMeasurable (fun x : E2 => ρ x • fderiv ℝ f (y - g • x)) volume :=
    hρ.1.continuous.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).stronglyMeasurable.comp_measurable
        (measurable_const.sub (measurable_const_smul g))).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun x => ρ x * K)
    (F := fun z x => ρ x • f (z - g • x)) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z =>
      (hρ.1.continuous.smul (hc z)).aestronglyMeasurable)
    (integrable_mollifier_smul hρ (hc y).aestronglyMeasurable fun x => hC _) hm ?_
    ((mollifier_integrable hρ).mul_const _) ?_).2
  · refine Filter.Eventually.of_forall fun x => (LipschitzWith.of_dist_le_mul
      fun a b => ?_).lipschitzOnWith
    have h := hf.dist_le_mul (a - g • x) (b - g • x)
    rw [dist_sub_right] at h
    rw [dist_smul₀, Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hρ.2.1 x) K.coe_nonneg),
      Real.norm_of_nonneg (hρ.2.1 x), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (hρ.2.1 x)
  · have hd : ∀ᵐ x : E2, DifferentiableAt ℝ f (y - g • x) :=
      (quasiMeasurePreserving_shift hg y).ae hf.ae_differentiableAt
    filter_upwards [hd] with x hx
    have h := hx.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (g • x))
    rw [ContinuousLinearMap.comp_id] at h
    exact h.const_smul (ρ x)

/-- The average as an integral against the rescaled kernel. -/
theorem average_eq_kernel (hg : 0 < g) (ρ : E2 → ℝ) (f : E2 → E) (y : E2) :
    average ρ g f y = (g^2)⁻¹ • ∫ v, ρ (g⁻¹ • v) • f (y - v) := by
  have h := Measure.integral_comp_smul (volume : Measure E2)
    (fun v => ρ (g⁻¹ • v) • f (y - v)) g
  simp only [inv_smul_smul₀ hg.ne'] at h
  rw [average, h, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

theorem contDiff_average [CompleteSpace E] (hρ : SmoothMollifier ρ) (hg : 0 < g) {f : E2 → E}
    (hf : Continuous f) : ContDiff ℝ 3 (average ρ g f) := by
  set κ : E2 → ℝ := fun v => ρ (g⁻¹ • v) with hκ
  have hs : HasCompactSupport κ :=
    (mollifier_compactSupport hρ).comp_smul (inv_ne_zero hg.ne')
  have hd : ContDiff ℝ 3 κ := hρ.1.comp (contDiff_id.const_smul g⁻¹)
  have e : average ρ g f =
      fun y => (g^2)⁻¹ • (convolution κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume) y := by
    funext y
    rw [average_eq_kernel hg, convolution_def]
    rfl
  rw [e]
  exact (hs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 3) hd
    hf.locallyIntegrable).const_smul _

/-- Averages of bounded fields are Lipschitz, with a constant fixed by ρ and g. -/
theorem exists_lipschitz_average (hρ : SmoothMollifier ρ) (hg : 0 < g) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (F : E2 → E) (K : ℝ), StronglyMeasurable F → (∀ u, ‖F u‖ ≤ K) →
      ∀ y y', ‖average ρ g F y - average ρ g F y'‖ ≤ Λ*K*‖y-y'‖ := by
  set κ : E2 → ℝ := fun v => ρ (g⁻¹ • v) with hκ
  have hs : HasCompactSupport κ :=
    (mollifier_compactSupport hρ).comp_smul (inv_ne_zero hg.ne')
  have hd : ContDiff ℝ 3 κ := hρ.1.comp (contDiff_id.const_smul g⁻¹)
  have hκc : Continuous κ := hd.continuous
  obtain ⟨Lκ, hL⟩ := hd.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  have hz : ∀ v : E2, g < ‖v‖ → κ v = 0 := by
    intro v hv
    refine hρ.2.2.1 _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hg.le, le_inv_mul_iff₀ hg, mul_one]
    exact hv.le
  set V := volume.real (Metric.closedBall (0 : E2) g) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨(g^2)⁻¹*(2*V*Lκ), by positivity, fun F K hF hK y y' => ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have flip : ∀ z, average ρ g F z = (g^2)⁻¹ • ∫ u, κ (z-u) • F u := by
    intro z
    rw [average_eq_kernel hg]
    congr 1
    rw [← integral_sub_left_eq_self (fun v => ρ (g⁻¹ • v) • F (z-v)) volume z]
    simp only [sub_sub_cancel]
    rfl
  have int : ∀ z, Integrable (fun u => κ (z-u) • F u) := by
    intro z
    have hi : Integrable (fun u => κ (z-u)) volume :=
      (hκc.integrable_of_hasCompactSupport hs).comp_sub_left z
    exact hi.smul_of_top_left
      (memLp_top_of_bound hF.aestronglyMeasurable K (Filter.Eventually.of_forall hK))
  set T := Metric.closedBall y g ∪ Metric.closedBall y' g with hT
  have hTv : volume.real T ≤ 2*V := by
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [hV, two_mul]
    simp only [measureReal_def, Measure.addHaar_closedBall_center]
  have hTm : MeasurableSet T := measurableSet_closedBall.union measurableSet_closedBall
  have hTf : volume T ≠ ⊤ :=
    (measure_union_lt_top measure_closedBall_lt_top measure_closedBall_lt_top).ne
  have key : ∀ u, ‖κ (y-u) • F u - κ (y'-u) • F u‖ ≤
      T.indicator (fun _ => Lκ*‖y-y'‖*K) u := by
    intro u
    by_cases hu : u ∈ T
    · rw [indicator_of_mem hu, ← sub_smul, norm_smul]
      refine mul_le_mul ?_ (hK u) (norm_nonneg _) (by positivity)
      have h := hL.dist_le_mul (y-u) (y'-u)
      rwa [dist_sub_right, dist_eq_norm, dist_eq_norm] at h
    · rw [indicator_of_notMem hu]
      simp only [hT, mem_union, Metric.mem_closedBall, not_or, not_le] at hu
      rw [hz (y-u) (by rw [← dist_eq_norm, dist_comm]; exact hu.1),
        hz (y'-u) (by rw [← dist_eq_norm, dist_comm]; exact hu.2)]
      simp
  rw [flip, flip, ← smul_sub, ← integral_sub (int y) (int y'), norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (g^2)⁻¹)]
  have h1 : ‖∫ u, (κ (y-u) • F u - κ (y'-u) • F u)‖ ≤ ∫ u, T.indicator (fun _ => Lκ*‖y-y'‖*K) u :=
    norm_integral_le_of_norm_le
      ((integrable_indicator_iff hTm).mpr (integrableOn_const hTf))
      (Filter.Eventually.of_forall key)
  rw [integral_indicator_const _ hTm, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hTv (by positivity : (0:ℝ) ≤ Lκ*‖y-y'‖*K)
  calc (g^2)⁻¹ * ‖∫ u, (κ (y-u) • F u - κ (y'-u) • F u)‖
      ≤ (g^2)⁻¹ * (2*V*(Lκ*‖y-y'‖*K)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = (g^2)⁻¹*(2*V*Lκ)*K*‖y-y'‖ := by ring

end SigmaModel.DelSampleMollification
