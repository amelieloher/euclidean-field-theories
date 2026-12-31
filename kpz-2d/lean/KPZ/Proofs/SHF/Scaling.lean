module

public import KPZ.Statements.SHF.Setting

/-!
# Scaling of flows and of limit points (SHF paper, Lemma 2.2)

Proofs of `KPZ.SHF.Scaling.partKernel.Stmt` and `KPZ.SHF.Scaling.partLimit.Stmt`
(`paper-shf/sections/02-setting.tex:82-101`, Lemma 2.2 `l.scaling`, (e.reduce)).

* `dilate_dilate`, `dilate_one`: `dilate` composes multiplicatively and `dilate 1` is the
  identity.
* `unitLength_add_two_mul_log`: `R_*(θ + 2 log R) = R_*(θ)/R`.
* `heatKernel_sq_mul_smul`: `p_{R²b}(Rx) = R⁻² p_b(x)`.
* `KPZ.SHF.scaling_partKernel`: the smoothed kernel and gain of `dilate R Z`, pathwise.
* `KPZ.SHF.scaling_partLimit`: `Z` is a `(θ + 2 log R)`-limit point iff `dilate R Z` is a
  θ-limit point.
-/

open MeasureTheory Real
open scoped ENNReal

namespace KPZ.SHF

/-- `dilate` composes multiplicatively. -/
public theorem dilate_dilate {Ω : Type*} (a b : ℝ) (Z : Flow Ω) :
    dilate a (dilate b Z) = dilate (a * b) Z := by
  funext s t ω
  simp only [dilate]
  rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg a), ← mul_pow, div_div, div_div, ← mul_pow]
  congr 2
  funext z
  simp [smul_smul]

/-- `dilate 1` is the identity. -/
public theorem dilate_one {Ω : Type*} (Z : Flow Ω) : dilate 1 Z = Z := by
  funext s t ω
  simp [dilate]

/-- `R_*(θ + 2 log R) = R_*(θ) R⁻¹`. -/
public theorem unitLength_add_two_mul_log (η : Mollifier) (θ : ℝ) {R : ℝ} (hR : 0 < R) :
    unitLength η (θ + 2 * Real.log R) = unitLength η θ * R⁻¹ := by
  rw [unitLength, unitLength, show (thetaStar η - (θ + 2 * Real.log R)) / 2 =
    (thetaStar η - θ) / 2 + -Real.log R by ring, Real.exp_add, Real.exp_neg, Real.exp_log hR]

/-- `p_{R²b}(R x) = R⁻² p_b(x)`. -/
public theorem heatKernel_sq_mul_smul {R : ℝ} (hR : R ≠ 0) (b : ℝ) (x : Plane) :
    heatKernel (R ^ 2 * b) (R • x) = (R ^ 2)⁻¹ * heatKernel b x := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have harg : -‖R • x‖ ^ 2 / (2 * (R ^ 2 * b)) = -‖x‖ ^ 2 / (2 * b) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show 2 * (R ^ 2 * b) = R ^ 2 * (2 * b) by ring, neg_div, neg_div,
      mul_div_mul_left _ _ h2]
  rw [heatKernel, heatKernel, harg, show 2 * π * (R ^ 2 * b) = R ^ 2 * (2 * π * b) by ring,
    mul_inv, mul_assoc]

private theorem measurable_heatKernel (b : ℝ) : Measurable (heatKernel b) := by
  unfold heatKernel
  fun_prop

private theorem measurable_heatKernel_pair (b : ℝ) (x y : Plane) :
    Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2)) :=
  (((measurable_heatKernel b).comp (by fun_prop)).mul
    ((measurable_heatKernel b).comp (by fun_prop))).ennreal_ofReal

private theorem flowKernel_dilate {Ω : Type*} (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (b s t : ℝ)
    (x y : Plane) (ω : Ω) :
    flowKernel Z b s t x y ω =
      ENNReal.ofReal (R ^ 2) *
        flowKernel (dilate R Z) (R ^ 2 * b) (R ^ 2 * s) (R ^ 2 * t) (R • x) (R • y) ω := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hcond : R ^ 2 * s + 2 * (R ^ 2 * b) < R ^ 2 * t ↔ s + 2 * b < t := by
    rw [show R ^ 2 * s + 2 * (R ^ 2 * b) = R ^ 2 * (s + 2 * b) by ring]
    exact mul_lt_mul_iff_right₀ hR2
  unfold flowKernel
  by_cases h : s + 2 * b < t
  · simp only [h, hcond.mpr h, ↓reduceIte, dilate]
    rw [show (R ^ 2 * s + R ^ 2 * b) / R ^ 2 = s + b by field_simp,
      show (R ^ 2 * t - R ^ 2 * b) / R ^ 2 = t - b by field_simp,
      lintegral_smul_measure, lintegral_map (measurable_heatKernel_pair _ _ _) (by fun_prop)]
    have hint : ∀ z : Plane × Plane,
        ENNReal.ofReal (heatKernel (R ^ 2 * b) (R • z.1 - R • x) *
            heatKernel (R ^ 2 * b) (R • y - R • z.2)) =
          ENNReal.ofReal (((R ^ 2)⁻¹) ^ 2) *
            ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2)) := by
      intro z
      rw [← smul_sub, ← smul_sub, heatKernel_sq_mul_smul hR.ne', heatKernel_sq_mul_smul hR.ne',
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    simp_rw [hint]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hR2.le, ← ENNReal.ofReal_mul (by positivity),
      show R ^ 2 * R ^ 2 * ((R ^ 2)⁻¹) ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  · simp only [h, mt hcond.mp h, ↓reduceIte]
    rw [← mul_sub, ← smul_sub,
      heatKernel_sq_mul_smul hR.ne', ← ENNReal.ofReal_mul hR2.le, ← mul_assoc,
      mul_inv_cancel₀ hR2.ne', one_mul]

/-- **Lemma 2.2, pathwise** (`02-setting.tex:82-92`). -/
public theorem scaling_partKernel : Scaling.partKernel.Stmt := by
  intro Ω _ Z R b s t x y ω hR _
  have hK := flowKernel_dilate Z hR b s t x y ω
  refine ⟨hK, ?_⟩
  have hR2 : 0 < R ^ 2 := by positivity
  rw [flowGain, flowGain, hK, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR2.le,
    ← mul_sub, ← smul_sub, heatKernel_sq_mul_smul hR.ne']
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **Lemma 2.2, the classes of limit points** (`02-setting.tex:82-92`, (e.reduce)). -/
public theorem scaling_partLimit : Scaling.partLimit.Stmt := by
  intro η θ R hR Ω _ P _ Z
  refine ⟨⟨?_, ?_⟩, fun a _ => dilate_dilate a R Z⟩
  · rintro ⟨Z₀, h₀, rfl⟩
    refine ⟨Z₀, h₀, ?_⟩
    rw [dilate_dilate, unitLength_add_two_mul_log η θ hR, mul_comm, mul_assoc,
      inv_mul_cancel₀ hR.ne', mul_one]
  · rintro ⟨Z₀, h₀, h⟩
    refine ⟨Z₀, h₀, ?_⟩
    calc Z = dilate R⁻¹ (dilate R Z) := by
          rw [dilate_dilate, inv_mul_cancel₀ hR.ne', dilate_one]
      _ = dilate (unitLength η (θ + 2 * Real.log R)) Z₀ := by
          rw [h, dilate_dilate, unitLength_add_two_mul_log η θ hR, mul_comm]

end KPZ.SHF
