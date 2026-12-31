module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Bridge.Convergence
import KPZ.Proofs.Foundations.Bridge.GaussianSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gaussian law and covariance of the Lévy–Ciesielski bridge
-/

namespace KPZ.Foundations

open Bridge MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal Topology ProbabilityTheory

noncomputable section

private def coordEval (s : unitInterval) (i : Fin 2) : C(unitInterval, Plane) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).comp (ContinuousMap.evalCLM ℝ s)

private def kernel (s t : unitInterval) (i j : Fin 2) : ℝ :=
  if i = j then min (s : ℝ) t - s * t else 0

private def combo {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) : C(unitInterval, Plane) →L[ℝ] ℝ :=
  ∑ a, w a • coordEval (s a) (i a)

private theorem combo_apply {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) (b : C(unitInterval, Plane)) :
    combo s i w b = ∑ a, w a * b (s a) (i a) := by
  simp only [combo, sum_apply, smul_apply]
  rfl

private def coeff {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) (p : ℕ × Fin 2) : ℝ :=
  ∑ a, if i a = p.2 then w a * schauder (p.1 + 1) (s a) else 0

private theorem coeff_action {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) (m : ℕ) (g : ℕ → Plane) :
    (∑ j : Fin 2, coeff s i w (m,j) * g m j) =
      combo s i w (schauderPath (m + 1) (g m)) := by
  rw [combo_apply]
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change w a * schauder (m + 1) (s a) * g m (i a) =
    w a * (schauder (m + 1) (s a) * g m (i a))
  ring

private theorem coeff_sq {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) (m : ℕ) :
    (∑ j : Fin 2, coeff s i w (m,j) ^ 2) =
      ∑ a, ∑ b, if i a = i b then
        (w a * w b) * (schauder (m + 1) (s a) * schauder (m + 1) (s b)) else 0 := by
  simp only [coeff, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : i a = i b
  · simp only [h, ite_true, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ]
    ring
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : i a = j
    · simp [hj, show i b ≠ j from fun hh => h (hj.trans hh.symm)]
    · simp [hj]

private def comboVariance {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) : ℝ :=
  ∑ a, ∑ b, (w a * w b) * kernel (s a) (s b) (i a) (i b)

private theorem hasSum_coeff_sq {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) : HasSum (fun m => ∑ j : Fin 2, coeff s i w (m,j) ^ 2)
      (comboVariance s i w) := by
  unfold comboVariance
  refine HasSum.congr_fun (hasSum_sum fun a (_ : a ∈ Finset.univ) =>
    hasSum_sum fun b (_ : b ∈ Finset.univ) => ?_) (fun m => (coeff_sq s i w m))
  by_cases h : i a = i b
  · simp only [h, kernel, ite_true]
    exact (hasSum_schauder_mul (s a) (s b)).mul_left _
  · simp only [h, kernel, ite_false, mul_zero]
    exact hasSum_zero

private theorem bridge_combo_law {A : Type*} [Fintype A] (s : A → unitInterval) (i : A → Fin 2)
    (w : A → ℝ) :
    0 ≤ comboVariance s i w ∧ HasLaw (combo s i w) (gaussianReal 0 (comboVariance s i w).toNNReal)
      stdBridge := by
  classical
  have hv := (hasSum_coeff_sq s i w).tendsto_sum_nat
  have hv0 : 0 ≤ comboVariance s i w :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hv fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hv0, (combo s i w).continuous.measurable.aemeasurable, ?_⟩
  have hc : HasLaw (fun g => combo s i w (levyCiesielski g))
      (gaussianReal 0 (comboVariance s i w).toNNReal) coefficientMeasure := by
    refine bridge_hasLaw_of_tendsto_sums coefficient_iIndep
      (fun p => coefficient_hasLaw p.1 p.2) (coeff s i w)
      (fun N => (Finset.range N) ×ˢ Finset.univ)
      ((combo s i w).continuous.measurable.comp_aemeasurable aemeasurable_levyCiesielski)
      ?_ ?_
    · simpa only [Finset.sum_product, Real.coe_toNNReal _ hv0] using hv
    · filter_upwards [ae_summable_schauderPath] with g hg
      simpa only [Finset.sum_product, coeff_action, ← map_sum, Function.comp_def] using
        ((combo s i w).continuous.tendsto (levyCiesielski g)).comp hg.hasSum.tendsto_sum_nat
  change (coefficientMeasure.map levyCiesielski).map (combo s i w) = _
  rw [AEMeasurable.map_map_of_aemeasurable (combo s i w).continuous.measurable.aemeasurable
    aemeasurable_levyCiesielski]
  exact hc.map_eq

private theorem coord_hasLaw (s : unitInterval) (i : Fin 2) :
    0 ≤ kernel s s i i ∧ HasLaw (fun b : C(unitInterval, Plane) => b s i)
      (gaussianReal 0 (kernel s s i i).toNNReal) stdBridge := by
  have h := bridge_combo_law (fun _ : Unit => s) (fun _ => i) (fun _ => 1)
  have he : ⇑(combo (fun _ : Unit => s) (fun _ => i) (fun _ => 1)) =
      (fun b : C(unitInterval, Plane) => b s i) := by
    funext b
    simp only [combo_apply, Fintype.sum_unique, one_mul]
  simpa only [comboVariance, Fintype.sum_unique, one_mul, he] using h

/-- Expand a linear functional on a finite family of planar vectors in scalar coordinates. -/
public theorem bridge_finset_linearForm {J : Type*} [Fintype J] (L : (J → Plane) →L[ℝ] ℝ) :
    ∃ w : J × Fin 2 → ℝ, ∀ b : J → Plane, L b = ∑ a, w a * b a.1 a.2 := by
  classical
  let U : ((J × Fin 2) → ℝ) →L[ℝ] J → Plane :=
    ContinuousLinearMap.pi fun t =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (t,i))
  let w (a : J × Fin 2) := (L.comp U) (fun b => if a = b then 1 else 0)
  refine ⟨w, fun b => ?_⟩
  have h := (L.comp U).toLinearMap.pi_apply_eq_sum_univ
    (fun a : J × Fin 2 => b a.1 a.2)
  have hU : U (fun a : J × Fin 2 => b a.1 a.2) = b := by
    funext j
    change WithLp.toLp 2 (WithLp.ofLp (b j)) = b j
    exact WithLp.toLp_ofLp _ _
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hU] at h
  simpa only [w, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm] using h

private theorem bridge_gaussianProcess :
    IsGaussianProcess (fun (t : unitInterval) (b : C(unitInterval, Plane)) => b t) stdBridge := by
  classical
  refine ⟨fun J => ?_⟩
  let X (b : C(unitInterval, Plane)) (t : J) := b t.1
  have hX : Measurable X := measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t.1
  refine ⟨hX.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  obtain ⟨w, hw⟩ := bridge_finset_linearForm L
  let s (a : J × Fin 2) := a.1.val
  let i (a : J × Fin 2) := a.2
  have he : L ∘ X = combo s i w := by
    funext b
    change L (X b) = combo s i w b
    rw [combo_apply]
    exact hw (X b)
  refine ⟨0, (comboVariance s i w).toNNReal, ?_⟩
  change (stdBridge.map X).map L = _
  rw [Measure.map_map L.continuous.measurable hX, he]
  exact (bridge_combo_law s i w).2.map_eq

private theorem kernel_symm (s t : unitInterval) (i j : Fin 2) :
    kernel s t i j = kernel t s j i := by
  unfold kernel
  simp only [eq_comm (a := i) (b := j), min_comm (a := (s : ℝ)), mul_comm (a := (s : ℝ))]

public theorem stdBridge : StdBridge.Stmt := by
  have hp : IsProbabilityMeasure KPZ.stdBridge :=
    (Measure.isProbabilityMeasure_map_iff aemeasurable_levyCiesielski).2 inferInstance
  refine ⟨hp, bridge_gaussianProcess, ?_, ?_⟩
  · intro s
    have hg := (bridge_gaussianProcess.hasGaussianLaw_eval s).integrable
    apply PiLp.ext
    intro i
    have h := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).integral_comp_comm hg
    change (∫ b : C(unitInterval, Plane), b s i ∂KPZ.stdBridge) =
      (∫ b : C(unitInterval, Plane), b s ∂KPZ.stdBridge) i at h
    rw [← h, (coord_hasLaw s i).2.integral_eq, integral_id_gaussianReal]
    rfl
  · intro s t i j
    let x (b : C(unitInterval, Plane)) := b s i
    let y (b : C(unitInterval, Plane)) := b t j
    have hx := coord_hasLaw s i
    have hy := coord_hasLaw t j
    have hxy := bridge_combo_law (![s,t] : Fin 2 → unitInterval) (![i,j] : Fin 2 → Fin 2)
      (fun _ => 1)
    have hsum : combo (![s,t] : Fin 2 → unitInterval) (![i,j] : Fin 2 → Fin 2) (fun _ => 1) =
        (fun b => x b + y b) := by
      funext b
      simp [combo_apply, Fin.sum_univ_two, x, y]
    have hvar : comboVariance (![s,t] : Fin 2 → unitInterval) (![i,j] : Fin 2 → Fin 2)
        (fun _ => 1) = kernel s s i i + 2 * kernel s t i j + kernel t t j j := by
      simp only [comboVariance, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul]
      rw [← kernel_symm s t i j]
      ring
    have hV := hxy.2.variance_eq
    rw [hsum, variance_id_gaussianReal, Real.coe_toNNReal _ hxy.1, hvar] at hV
    have hxV := hx.2.variance_eq
    have hyV := hy.2.variance_eq
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hx.1] at hxV
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hy.1] at hyV
    have hxl := hx.2.hasGaussianLaw.memLp_two
    have hyl := hy.2.hasGaussianLaw.memLp_two
    have ha := variance_fun_add hxl hyl
    have hcov : cov[x, y; KPZ.stdBridge] = kernel s t i j := by
      change Var[fun b => x b + y b; KPZ.stdBridge] = _ at ha
      rw [hV, hxV, hyV] at ha
      linarith
    have hx0 := hx.2.integral_eq
    have hy0 := hy.2.integral_eq
    rw [integral_id_gaussianReal] at hx0 hy0
    rw [covariance_eq_sub hxl hyl, hx0, hy0, mul_zero, sub_zero] at hcov
    exact hcov

end

end KPZ.Foundations
