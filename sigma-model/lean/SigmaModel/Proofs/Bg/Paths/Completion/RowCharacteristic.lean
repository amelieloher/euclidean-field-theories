module

public import SigmaModel.Proofs.Bg.Paths.Completion.Characteristic
public import SigmaModel.Proofs.Bg.Paths.Completion.RowMeasure

/-!
# Weighted characteristic tests of the completed row

The Gaussian identification from L8236 for discrete martingale increments.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d N : ℕ}

lemma quad_sub (A B : Cov d) (ξ : Amb d) :
    inner ℝ ξ (applyCov (A - B) ξ) =
      inner ℝ ξ (applyCov A ξ) - inner ℝ ξ (applyCov B ξ) := by
  simp only [applyCov, map_sub, _root_.sub_apply, inner_sub_right]

lemma quad_sum {ι : Type*} [Fintype ι] (A : ι → Cov d) (ξ : Amb d) :
    inner ℝ ξ (applyCov (∑ i, A i) ξ) = ∑ i, inner ℝ ξ (applyCov (A i) ξ) := by
  simp only [applyCov, map_sum, _root_.sum_apply, inner_sum]

omit [MeasurableSpace Ω] in
private lemma quad_measurable {m : MeasurableSpace Ω} {A : Ω → Cov d}
    (hA : @Measurable Ω (Cov d) m _ A) (ξ : Amb d) :
    @Measurable Ω ℝ m _ (fun o => inner ℝ ξ (applyCov (A o) ξ)) :=
  (show Continuous (fun x : Amb d => inner ℝ ξ x) by fun_prop).measurable.comp
    (measurable_applyCov hA measurable_const)

namespace MeshRow

variable (R : MeshRow P d N)

/-- Scalar projection of the recolored increment. -/
noncomputable def projected (a : ℝ) (ξ : Amb d) (k : Fin N) (o : Ω) : ℝ :=
  inner ℝ ξ (R.changed a k o)

/-- Scalar variance of the Gaussian correction. -/
noncomputable def correctionVariance (a : ℝ) (ξ : Amb d) (k : Fin N) (o : Ω) : ℝ :=
  inner ℝ ξ (applyCov (R.residual a k o) ξ)

/-- Scalar target variance. -/
noncomputable def targetVariance (ξ : Amb d) (k : Fin N) (o : Ω) : ℝ :=
  inner ℝ ξ (applyCov (R.target k o) ξ)

omit [IsProbabilityMeasure P] in
lemma projected_bound {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) (o : Ω) :
    |R.projected a ξ k o| ≤ (‖ξ‖ * Real.sqrt (R.cap / a)) * ‖R.step k o‖ := by
  rw [mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (R.changed_bound ha k o) (norm_nonneg _))

omit [IsProbabilityMeasure P] in
lemma projected_measurable (a : ℝ) (ξ : Amb d) (k : Fin N) :
    @Measurable Ω ℝ (R.filtration (k.val + 1)) _ (R.projected a ξ k) :=
  (show Continuous (fun x : Amb d => inner ℝ ξ x) by fun_prop).measurable.comp
    (R.changed_measurable a k)

omit [IsProbabilityMeasure P] in
lemma projected_memLp {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) :
    MemLp (R.projected a ξ k) 4 P := by
  have h : AEStronglyMeasurable (R.projected a ξ k) P :=
    ((R.projected_measurable a ξ k).mono (R.filtration.le _) le_rfl).aestronglyMeasurable
  exact ((R.step_memLp k).norm.const_mul _).mono' h
    (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using R.projected_bound ha ξ k o)

lemma projected_ce {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) :
    condExp (R.filtration k.val) P (R.projected a ξ k) =ᵐ[P] 0 :=
  conditional_inner_mean (R.filtration.le k.val)
    ((R.changed_memLp ha k).mono_exponent (by norm_num)) (R.changed_centered ha k) ξ

lemma projected_sq_ce {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) :
    condExp (R.filtration k.val) P (fun o => R.projected a ξ k o ^ 2) =ᵐ[P]
      fun o => R.targetVariance ξ k o - R.correctionVariance a ξ k o := by
  have h := conditional_inner_sq (R.filtration.le k.val)
    ((R.changed_memLp ha k).mono_exponent (by norm_num)) ξ
  filter_upwards [h, R.changed_cov ha k] with o ho hcov
  change condExp _ P (fun o => inner ℝ ξ (R.changed a k o) ^ 2) o = _
  rw [ho, hcov, quad_sub]
  rfl

omit [IsProbabilityMeasure P] in
lemma correctionVariance_nonneg {a : ℝ} (ha : 0 ≤ a) (ξ : Amb d) (k : Fin N) (o : Ω) :
    0 ≤ R.correctionVariance a ξ k o := (quad_trace_bound (R.residual_psd ha k o) ξ).1

omit [IsProbabilityMeasure P] in
lemma correctionVariance_le {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) (o : Ω) :
    R.correctionVariance a ξ k o ≤ R.targetVariance ξ k o := by
  have h := (quad_trace_bound (R.changed_cov_psd ha k o) ξ).1
  rw [quad_sub] at h
  exact sub_nonneg.mp h

omit [IsProbabilityMeasure P] in
lemma targetVariance_le (ξ : Amb d) (k : Fin N) (o : Ω) :
    R.targetVariance ξ k o ≤ R.cap * ‖ξ‖ ^ 2 :=
  (quad_trace_bound (R.target_psd k o) ξ).2.trans
    (mul_le_mul_of_nonneg_right (R.target_trace k o) (sq_nonneg _))

lemma projected_integral_sq_le {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) :
    (∫ o, R.projected a ξ k o ^ 2 ∂P) ≤ R.cap * ‖ξ‖ ^ 2 := by
  rw [← integral_condExp (R.filtration.le k.val), integral_congr_ae (R.projected_sq_ce ha ξ k)]
  have hi : Integrable (fun o => R.targetVariance ξ k o - R.correctionVariance a ξ k o) P :=
    integrable_condExp.congr (R.projected_sq_ce ha ξ k)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const _) (fun o =>
      (sub_le_self _ (R.correctionVariance_nonneg ha.le ξ k o)).trans (R.targetVariance_le ξ k o))

lemma projected_integral_fourth_le {a : ℝ} (ha : 0 < a) (ξ : Amb d) (k : Fin N) :
    (∫ o, |R.projected a ξ k o| ^ 4 ∂P) ≤
      (‖ξ‖ * Real.sqrt (R.cap / a)) ^ 4 * ∫ o, ‖R.step k o‖ ^ 4 ∂P := by
  rw [← integral_const_mul]
  have hp : MemLp (R.projected a ξ k) 4 P := R.projected_memLp ha ξ k
  have hi : Integrable (fun o => |R.projected a ξ k o| ^ 4) P :=
    hp.integrable_norm_pow' (p := 4)
  refine integral_mono hi (((R.step_memLp k).integrable_norm_pow' (p := 4)).const_mul _) fun o => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (R.projected_bound ha ξ k o) 4

private lemma prod_gaussianChar {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (∏ i, gaussianChar (s i)) = gaussianChar (∑ i, s i) := by
  simp only [gaussianChar, ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma prod_dampedChar (t r : Fin N → ℝ) :
    (∏ k, dampedChar (t k) (r k)) = dampedChar (∑ k, t k) (∑ k, r k) := by
  simp only [dampedChar, Finset.prod_mul_distrib, prod_gaussianChar, ← Complex.exp_sum,
    Complex.ofReal_sum, Finset.mul_sum]

lemma law_characteristic_error {a : ℝ} (ha : 0 < a) {E : Ω → Amb n} (hE : Measurable E)
    (hE₀ : @Measurable Ω (Amb n) (R.filtration 0) _ E) (ξ : Amb d)
    {φ : Amb n → ℂ} (hφ : Measurable φ) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ e, ‖φ e‖ ≤ M) :
    ‖(∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))
          ∂(R.law a hE : Measure (Amb n × Amb d × Amb d))) -
        ∫ o, φ (E o) * gaussianChar (inner ℝ ξ (applyCov (∑ k, R.target k o) ξ)) ∂P‖ ≤
      M * ((4 + Real.exp 1) * (∑ k, ∫ o, |R.projected a ξ k o| ^ 3 ∂P) +
        3 * (N : ℝ) * (R.cap * ‖ξ‖ ^ 2) ^ 2) := by
  rw [R.law_char ha.le hE ξ hφ hM]
  have h := row_characteristic_bound (P := P) R.filtration (R.projected a ξ)
    (R.correctionVariance a ξ) (R.targetVariance ξ) (φ ∘ E) M (R.cap * ‖ξ‖ ^ 2)
    hM₀ (mul_nonneg R.cap_nonneg (sq_nonneg _)) (hφ.comp hE₀) (fun o => hM (E o))
    (fun k => ⟨R.projected_measurable a ξ k, (R.projected_memLp ha ξ k).mono_exponent
      (by norm_num)⟩)
    (fun k => quad_measurable (R.residual_measurable a k) ξ)
    (fun k => quad_measurable (R.target_measurable k) ξ)
    (R.correctionVariance_nonneg ha.le ξ) (R.correctionVariance_le ha ξ)
    (R.targetVariance_le ξ) (R.projected_ce ha ξ) (R.projected_sq_ce ha ξ)
  simp only [Function.comp_apply, prod_dampedChar, prod_gaussianChar, projected,
    correctionVariance, targetVariance] at h
  simp only [inner_sum, noiseCov, quad_sum]
  refine h.trans_eq ?_
  simp only [projected]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end MeshRow

end SigmaModel.Bg.GaussCompletion
