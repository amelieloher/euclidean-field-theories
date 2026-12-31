module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S1112.CutoffData.Cosines
import Phi44Eps.Proofs.S9.BackwardPath.Rates

/-!
# The Fourier transforms of `𝒫_r`, `𝒱_{n,r}` and of their traces

Paper `paper/phi44eps.tex`, lines 4261–4303. By e.ampl.data the transforms are those of `P_*`, `μ_{n,*}` at the frequency `r q`, with explicit factors. For the kernel, `Q_r(rx) = α d_r r⁻³ k(x)`. The displacement of one point
multiplies the transform by the transforms of `P_*` and `K`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.CutoffData

/-- The linear form `z ↦ ∑ᵢ qᵢ·zᵢ` on configurations. -/
noncomputable def configPair {m : ℕ} (q : Fin m → Space) : (Fin m → Space) →L[ℝ] ℝ := ∑ i, (innerSL ℝ (q i)).comp (ContinuousLinearMap.proj i)

theorem configPair_apply {m : ℕ} (q z : Fin m → Space) : configPair q z = ∑ i, ⟪q i, z i⟫ := by simp [configPair]

theorem configPair_translate {m : ℕ} {q : Fin m → Space} (h : ∑ i, q i = 0) (z : Fin m → Space) (c : Space) : configPair q (fun i => z i + c) = configPair q z := by
  simp only [configPair_apply, inner_add_right, sum_add_distrib, ← sum_inner, h, inner_zero_left, add_zero]

theorem configPair_add_single {m : ℕ} (q z : Fin m → Space) (i : Fin m) (v : Space) : configPair q (z + Pi.single i v) = configPair q z + ⟪q i, v⟫ := by
  rw [map_add, configPair_apply q (Pi.single i v), sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]

variable {ε r : ℝ}

theorem measureFourier_fixedCutCov (hχ : 0 ≤ fixedScaledChi ε) (hr : 0 < r) (q : Space) :
    measureFourier (fixedCutCov ε r) q = fixedScaledChi ε * r ^ alphaExp ε * ∫ x, Real.cos (r * innerSL ℝ q x) ∂fixedProfile ε := by
  rw [measureFourier, fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [inner_smul_right, innerSL_apply_apply]

private theorem measurable_dilate {m : ℕ} (r : ℝ) : Measurable fun (z : Fin m → Space) i => r • z i := by fun_prop

theorem configFourier_smul_map {m : ℕ} (μ : Measure (Fin m → Space)) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (q : Fin m → Space) :
    configFourier (ENNReal.ofReal c • μ.map fun z i => r • z i) q = c * ∫ z, Real.cos (r * configPair q z) ∂μ := by
  rw [configFourier, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    integral_map (measurable_dilate r).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [configPair_apply, inner_smul_right, mul_sum]

theorem configFourier_fixedCutShape (hχ : 0 ≤ fixedScaledChi ε) (hr : 0 < r) (n : ℕ) (q : Fin (2 * n) → Space) :
    configFourier (fixedCutShape ε n r) q = fixedScaledChi ε ^ (2 * n) * r ^ (n * alphaExp ε + 3 * (n - 1)) * ∫ z, Real.cos (r * configPair q z) ∂fixedShape ε n :=
  configFourier_smul_map _ (by positivity) r q

/-! ### Traces -/

theorem integral_configTrace {k : Space → ℝ} (hk : Continuous k) (h0 : ∀ x, 0 ≤ k x) {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) {f : (Fin m → Space) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂configTrace k μ = ∫ z, k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i)) ∂μ := by
  have hm : Measurable fun (z : Fin (m + 2) → Space) (i : Fin m) => z (Fin.castAdd 2 i) := by fun_prop
  rw [configTrace, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop))) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem continuous_heatKernel (r : ℝ) : Continuous (spaceHeatKernel r) := by unfold spaceHeatKernel; fun_prop

/-- `Q_r(rx) = α d_r r⁻³ k(x)`. -/
theorem cutDensity_smul (hr : 0 < r) (x : Space) : cutDensity ε r (r • x) = alphaExp ε * cutMass ε r * (r ^ 3)⁻¹ * spaceHeatKernel 1 x := by
  have h : ‖x‖ = ‖r • x‖ / r := by rw [norm_smul, Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr.ne']
  rw [BackPath.spaceHeatKernel_scale hr one_pos h, mul_one, cutDensity]
  field_simp

/-- The trace of a rescaled measure. -/
theorem configFourier_configTrace (hd : 0 ≤ alphaExp ε * cutMass ε r) (hr : 0 < r) {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) {c : ℝ} (hc : 0 ≤ c) (q : Fin m → Space) :
    configFourier (configTrace (cutDensity ε r) (ENNReal.ofReal c • μ.map fun z i => r • z i)) q =
      c * (alphaExp ε * cutMass ε r * (r ^ 3)⁻¹) * ∫ z, Real.cos (r * configPair q z) ∂configTrace (spaceHeatKernel 1) μ := by
  have hk : Continuous (cutDensity ε r) := continuous_const.mul (continuous_heatKernel r)
  rw [configFourier, integral_configTrace hk (fun x => mul_nonneg hd (spaceHeatKernel_nonneg r x)) _ (by fun_prop),
    integral_configTrace (continuous_heatKernel 1) (spaceHeatKernel_nonneg 1) _ (by fun_prop), integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    integral_map (measurable_dilate r).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), mul_assoc, ← integral_const_mul (alphaExp ε * cutMass ε r * (r ^ 3)⁻¹)]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [← smul_sub, cutDensity_smul hr, configPair_apply, inner_smul_right, mul_sum]
  ring

theorem measureFourier_pairTrace (μ : Measure (Fin 4 → Space)) (q : Space) :
    measureFourier (pairTrace ε r μ) q = configFourier (configTrace (cutDensity ε r) (m := 2) μ) ![q, -q] := by
  rw [measureFourier, pairTrace, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), configFourier]
  simp only [Fin.sum_univ_two, inner_add_right, inner_neg_right, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left, sub_eq_add_neg]

/-! ### Displacements -/

/-- The transform of a displacement by `K`. -/
theorem integral_cos_heat (b r : ℝ) (q : Space) : ∫ y, Real.cos (b + r * ⟪q, y⟫) ∂heatLaw = Real.cos b * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) := by
  have h := integral_cos_add heatLaw_even (innerSL ℝ (r • q)) b
  simp only [innerSL_apply_apply] at h
  rw [integral_heatLaw_cos, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  simpa only [inner_smul_left, RCLike.conj_to_real] using h

/-- The transform of a displacement by `P * K` factorises. -/
theorem integral_cos_conv {P : Measure Space} [IsFiniteMeasure P] (hP : P.map (fun x => -x) = P) (a r : ℝ) (q : Space) :
    ∫ v, Real.cos (a + r * ⟪q, v⟫) ∂P.conv heatLaw = Real.cos a * ((∫ x, Real.cos (r * innerSL ℝ q x) ∂P) * Real.exp (-(r ^ 2 * ‖q‖ ^ 2))) := by
  have hc : Continuous fun v : Space => Real.cos (a + r * ⟪q, v⟫) := by fun_prop
  have h1 := integral_cos_add hP (r • innerSL ℝ q) a
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply] at h1 ⊢
  rw [Measure.conv, integral_map (by fun_prop) hc.aestronglyMeasurable, integral_prod _ (integrable_cos (by fun_prop))]
  simp only [inner_add_right, mul_add, ← add_assoc, integral_cos_heat]
  rw [integral_mul_const, h1, mul_assoc]

/-- The transform after a displacement of the point `zᵢ` with the law `P * K`. -/
theorem integral_cos_jump {P : Measure Space} [IsFiniteMeasure P] (hP : P.map (fun x => -x) = P) {m : ℕ} (μ : Measure (Fin m → Space)) (q : Fin m → Space) (r : ℝ) (i : Fin m) :
    ∫ z, ∫ v, Real.cos (r * configPair q (z + Pi.single i v)) ∂P.conv heatLaw ∂μ =
      (∫ x, Real.cos (r * innerSL ℝ (q i) x) ∂P) * Real.exp (-(r ^ 2 * ‖q i‖ ^ 2)) * ∫ z, Real.cos (r * configPair q z) ∂μ := by
  simp only [configPair_add_single, mul_add, integral_cos_conv hP]
  rw [integral_mul_const, mul_comm]

end Phi44Eps.Proofs.CutoffData
