module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Transforms

/-!
# The transforms at small frequencies

Paper `paper/phi44eps.tex`, line 4529: the transform of a measure of total mass zero with second moments is of second order at the frequency zero.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C ε r : ℝ}

/-- `|cos(∑ qᵢ·zᵢ) - 1| ≤ (∑|qᵢ|)² (1 + diam(z)²)` if `∑ qᵢ = 0`. -/
theorem abs_cos_sub_one_le {m : ℕ} [NeZero m] (q z : Fin m → Space) (hq : ∑ i, q i = 0) : |Real.cos (∑ i, ⟪q i, z i⟫) - 1| ≤ (∑ i, ‖q i‖) ^ 2 * (1 + configDiam z ^ 2) := by
  have h1 : ∑ i, ⟪q i, z i⟫ = ∑ i, ⟪q i, z i - z 0⟫ := by simp only [inner_sub_right, Finset.sum_sub_distrib, ← sum_inner, hq, inner_zero_left, sub_zero]
  have h2 : |∑ i, ⟪q i, z i⟫| ≤ (∑ i, ‖q i‖) * configDiam z := by
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded (mem_range_self i) (mem_range_self 0)
  have h3 := Real.one_sub_sq_div_two_le_cos (x := ∑ i, ⟪q i, z i⟫)
  have h4 : (∑ i, ⟪q i, z i⟫) ^ 2 ≤ ((∑ i, ‖q i‖) * configDiam z) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  rw [abs_of_nonpos (sub_nonpos.2 (Real.cos_le_one _))]
  nlinarith [sq_nonneg (∑ i, ‖q i‖), sq_nonneg (∑ i, ⟪q i, z i⟫)]

private theorem abs_le_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ} {a K : ℝ} (ha : 0 ≤ a) (hf : ∀ x, |f x| ≤ a * w x)
    (hw : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal K) : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal (a * K) := by
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (w x) ∂μ := lintegral_mono fun x => by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul ha]
        exact ENNReal.ofReal_le_ofReal (hf x)
    _ = ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (w x) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul ha]
        gcongr

/-- A signed measure of total mass zero. -/
theorem abs_signedConfigFourier_le {m : ℕ} [NeZero m] {μ : SignedMeasure (Fin m → Space)} (h0 : μ univ = 0) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂μ.variation ≤ ENNReal.ofReal K) {q : Fin m → Space} (hq : ∑ i, q i = 0) :
    |signedConfigFourier μ q| ≤ (∑ i, ‖q i‖) ^ 2 * K := by
  have := finite_variation μ
  have h1 : Integrable (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) μ.variation := vintegrable μ (Continuous.aestronglyMeasurable (by fun_prop)) fun _ => Real.abs_cos_le_one _
  have h2 : signedConfigFourier μ q = ∫ᵛ z, (Real.cos (∑ i, ⟪q i, z i⟫) - 1) ∂•μ := by
    rw [VectorMeasure.integral_fun_sub h1 (integrable_const 1), signedConfigFourier]
    simp [VectorMeasure.integral_const, h0]
  have h3 := (KernelNorm.enorm_integral_le μ _).trans (abs_le_of_moment (sq_nonneg _) (fun z => abs_cos_sub_one_le q z hq) hw)
  rw [← h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- A positive measure on configurations. -/
theorem abs_configFourier_sub_le {m : ℕ} [NeZero m] {μ : Measure (Fin m → Space)} [IsFiniteMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hw : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂μ ≤ ENNReal.ofReal K) {q : Fin m → Space} (hq : ∑ i, q i = 0) :
    |configFourier μ q - μ.real univ| ≤ (∑ i, ‖q i‖) ^ 2 * K := by
  have h1 : Integrable (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) μ := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have h2 : configFourier μ q - μ.real univ = ∫ z, (Real.cos (∑ i, ⟪q i, z i⟫) - 1) ∂μ := by
    rw [integral_sub h1 (integrable_const 1), configFourier]
    simp
  have h3 := (enorm_integral_le_lintegral_enorm _).trans (abs_le_of_moment (sq_nonneg _) (fun z => abs_cos_sub_one_le q z hq) hw)
  rw [← h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- A positive measure on `ℝ³`. -/
theorem abs_measureFourier_sub_le {μ : Measure Space} [IsFiniteMeasure μ] {K : ℝ} (hK : 0 ≤ K) (hw : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal K) (q : Space) :
    |measureFourier μ q - μ.real univ| ≤ ‖q‖ ^ 2 * K := by
  have h1 : Integrable (fun x : Space => Real.cos ⟪q, x⟫) μ := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have h2 : measureFourier μ q - μ.real univ = ∫ x, (Real.cos ⟪q, x⟫ - 1) ∂μ := by
    rw [integral_sub h1 (integrable_const 1), measureFourier]
    simp
  have h4 (x : Space) : |Real.cos ⟪q, x⟫ - 1| ≤ ‖q‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    have h5 := abs_real_inner_le_norm q x
    have h6 := Real.one_sub_sq_div_two_le_cos (x := ⟪q, x⟫)
    have h7 : ⟪q, x⟫ ^ 2 ≤ (‖q‖ * ‖x‖) ^ 2 := sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2
    rw [abs_of_nonpos (sub_nonpos.2 (Real.cos_le_one _))]
    nlinarith [sq_nonneg ‖q‖, sq_nonneg ⟪q, x⟫]
  have h3 := (enorm_integral_le_lintegral_enorm _).trans (abs_le_of_moment (sq_nonneg _) h4 hw)
  rw [← h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

private theorem abs_prod_four_le {M : ℝ} {u : Fin 4 → ℝ} (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M) : |∏ i, u i - M ^ 4| ≤ M ^ 3 * ∑ i, |u i - M| := by
  have e : ∏ i, u i - M ^ 4 = (u 0 - M) * (u 1 * u 2 * u 3) + M * (u 1 - M) * (u 2 * u 3) + M ^ 2 * (u 2 - M) * u 3 + M ^ 3 * (u 3 - M) := by
    rw [Fin.prod_univ_four]; ring
  have h2 : |u 2 * u 3| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul (hu 2) (hu 3) (abs_nonneg _) hM
  have h3 : |u 1 * u 2 * u 3| ≤ M ^ 3 := by rw [mul_assoc, abs_mul, pow_succ']; exact mul_le_mul (hu 1) h2 (abs_nonneg _) hM
  rw [e, Fin.sum_univ_four]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [abs_mul, abs_pow, abs_of_nonneg hM] at h2 h3 ⊢
  have k0 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (u 0 - M))
  have k1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hM (abs_nonneg (u 1 - M)))
  have k2 := mul_le_mul_of_nonneg_left (hu 3) (mul_nonneg (pow_nonneg hM 2) (abs_nonneg (u 2 - M)))
  nlinarith

/-- `ℛ̂_1` is of second order at the frequency zero (with a constant that depends on `ε`). -/
theorem Small.exists_R_decay (H : Small C ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Fin 4 → Space, ∑ i, q i = 0 → |signedConfigFourier (vertexDefect ε 1) q| ≤ B * (∑ i, ‖q i‖) ^ 2 := by
  have hP := H.flow.finP 1 one_pos
  have hV := H.finV 2 (by norm_num) 1
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have hK : 0 ≤ C * ε ^ (2 - 1) := by have := H.pos; positivity
  set c : ℝ := 6 * fixedCoupling ε * 1 ^ (-ε) with hc
  have hc0 : 0 ≤ c := H.coupling_factor one_pos
  set M : ℝ := (fixedCutCov ε 1).real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have h0 : (fixedCutShape ε 2 1).real univ = c * M ^ 4 := by
    have h := H.R_eq one_pos 0 (by simp)
    have := finite_variation (vertexDefect ε 1)
    have h1 : signedConfigFourier (vertexDefect ε 1) 0 = 0 := by simp [signedConfigFourier, VectorMeasure.integral_const, H.vertexMass 1 one_pos]
    rw [h1] at h
    simp only [configFourier, measureFourier, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, Real.cos_zero, integral_const, smul_eq_mul, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
    linarith
  refine ⟨C * ε ^ (2 - 1) + c * (M ^ 3 * (4 * C)), by positivity, fun q hq => ?_⟩
  have h1 := abs_configFourier_sub_le (μ := fixedCutShape ε 2 1) hK (H.momentV 2 (Or.inl rfl)) hq
  have h2 := abs_prod_four_le hM0 fun i => abs_measureFourier_le (fixedCutCov ε 1) (q i)
  have h3 : ∑ i, |measureFourier (fixedCutCov ε 1) (q i) - M| ≤ 4 * C * (∑ i, ‖q i‖) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => (abs_measureFourier_sub_le hC H.momentP (q i)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (Finset.single_le_sum (f := fun i => ‖q i‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)) 2) hC)).trans_eq ?_
    simp
    ring
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hM0 3))) hc0
  rw [H.R_eq one_pos q hq, ← hc]
  have e : configFourier (fixedCutShape ε 2 1) q - c * ∏ i, measureFourier (fixedCutCov ε 1) (q i) =
      (configFourier (fixedCutShape ε 2 1) q - (fixedCutShape ε 2 1).real univ) - c * (∏ i, measureFourier (fixedCutCov ε 1) (q i) - M ^ 4) := by rw [h0]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc0]
  refine (add_le_add h1 h4).trans_eq ?_
  ring

/-- The bound of `𝒮̂_r`, from e.ampl.Sbound and the scaling. -/
theorem Small.abs_S_le (H : Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    |signedConfigFourier (vertexForcing ε r) q| ≤ r ^ (4 * alphaExp ε - ε) * ((r * ∑ i, ‖q i‖) ^ 2 * (C * ε ^ 2)) := by
  have hK : 0 ≤ C * ε ^ 2 := mul_nonneg (zero_le_one.trans H.one_le) (sq_nonneg ε)
  have h := abs_signedConfigFourier_le (H.forcingMass 1 one_pos) hK H.forcingMoment (sum_smul_zero hq r)
  rw [H.S_scale hr q hq, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (by positivity)
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, Finset.mul_sum]

/-- The bound of `ℛ̂_r`, uniform in the frequencies. -/
theorem Small.abs_R_le (H : Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) : |signedConfigFourier (vertexDefect ε r) q| ≤ r ^ (4 * alphaExp ε - ε) * (C * ε ^ 2) := by
  have hK : 0 ≤ C * ε ^ 2 := mul_nonneg (zero_le_one.trans H.one_le) (sq_nonneg ε)
  rw [H.R_scale hr q hq, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := abs_vintegral_le (vertexDefect ε 1) (f := fun z => Real.cos (∑ i, ⟪(r • q) i, z i⟫)) zero_le_one fun _ => Real.abs_cos_le_one _
  rw [one_mul] at h
  exact h.trans (tv_le_of_le hK H.defectTotal)

end Phi44Eps.Proofs.SmallEps
