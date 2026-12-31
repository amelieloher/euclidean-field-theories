module

public import SigmaModel.Proofs.Bg.Paths.Completion.Conditional

/-!
# Regularized mesh rows for GaussCompletion

Regularized finite-dimensional whitening and recoloring at L8224.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d N : ℕ}

/-- A finite row of centered increments with initially measurable target covariances. -/
structure MeshRow (P : Measure Ω) (d N : ℕ) where
  filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  step : Fin N → Ω → Amb d
  target : Fin N → Ω → Cov d
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  step_measurable : ∀ k, @Measurable Ω (Amb d) (filtration (k.val + 1)) _ (step k)
  step_memLp : ∀ k, MemLp (step k) 4 P
  centered : ∀ k i, condExp (filtration k.val) P (fun o => step k o i) =ᵐ[P] 0
  target_measurable : ∀ k, @Measurable Ω (Cov d) (filtration 0) _ (target k)
  target_psd : ∀ k o, (target k o).PosSemidef
  target_trace : ∀ k o, (target k o).trace ≤ cap

namespace MeshRow

variable (R : MeshRow P d N)

/-- The positive representative of the conditional covariance matrix. -/
noncomputable def source (k : Fin N) (o : Ω) : Cov d :=
  let Q := conditionalCovariance (R.filtration k.val) P (R.step k) o
  CFC.sqrt Q * CFC.sqrt Q

omit [IsProbabilityMeasure P] in
lemma source_measurable (k : Fin N) :
    @Measurable Ω (Cov d) (R.filtration k.val) _ (R.source k) := by
  exact (sqrt_cov_measurable.comp (conditionalCovariance_measurable (R.step k))).mul
    (sqrt_cov_measurable.comp (conditionalCovariance_measurable (R.step k)))

omit [IsProbabilityMeasure P] in
lemma source_psd (k : Fin N) (o : Ω) : (R.source k o).PosSemidef := by
  let Q := conditionalCovariance (R.filtration k.val) P (R.step k) o
  let S := CFC.sqrt Q
  have hS : Sᴴ = S := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  change (S * S).PosSemidef
  simpa only [hS] using Matrix.posSemidef_self_mul_conjTranspose S

lemma source_ae (k : Fin N) : R.source k =ᵐ[P]
    conditionalCovariance (R.filtration k.val) P (R.step k) := by
  filter_upwards [conditionalCovariance_psd (R.filtration.le k.val)
    ((R.step_memLp k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))] with o ho
  exact CFC.sqrt_mul_sqrt_self _ ho.nonneg

/-- Predictable linear map for the regularized recoloring. -/
noncomputable def transform (a : ℝ) (k : Fin N) (o : Ω) : Cov d :=
  recolor a (R.source k o) (R.target k o)

/-- Recolored increment before adding its Gaussian covariance correction. -/
noncomputable def changed (a : ℝ) (k : Fin N) (o : Ω) : Amb d :=
  applyCov (R.transform a k o) (R.step k o)

/-- Covariance of the noise correction for one increment. -/
noncomputable def residual (a : ℝ) (k : Fin N) (o : Ω) : Cov d :=
  a • (R.transform a k o * (R.transform a k o)ᵀ)

omit [IsProbabilityMeasure P] in
lemma target_measurable_at (k : Fin N) (i : ℕ) :
    @Measurable Ω (Cov d) (R.filtration i) _ (R.target k) :=
  (R.target_measurable k).mono (R.filtration.mono (Nat.zero_le _)) le_rfl

omit [IsProbabilityMeasure P] in
lemma transform_measurable (a : ℝ) (k : Fin N) :
    @Measurable Ω (Cov d) (R.filtration k.val) _ (R.transform a k) := by
  exact @recolor_measurable d Ω (R.filtration k.val) _ _
    (R.source_measurable k) (R.target_measurable_at k k.val) a

omit [IsProbabilityMeasure P] in
lemma residual_measurable (a : ℝ) (k : Fin N) :
    @Measurable Ω (Cov d) (R.filtration k.val) _ (R.residual a k) := by
  have htr : Measurable (fun T : Cov d => Tᵀ) :=
    Matrix.measurable_iff.mpr fun _ _ => Matrix.measurable_apply
  have ht : Measurable (fun T : Cov d => a • (T * Tᵀ)) :=
    (measurable_id.mul htr).const_smul a
  exact ht.comp (R.transform_measurable a k)

omit [IsProbabilityMeasure P] in
lemma residual_psd {a : ℝ} (ha : 0 ≤ a) (k : Fin N) (o : Ω) :
    (R.residual a k o).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (R.transform a k o)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul ha

omit [IsProbabilityMeasure P] in
lemma transformed_covariance {a : ℝ} (ha : 0 < a) (k : Fin N) (o : Ω) :
    let T := R.transform a k o
    T * R.source k o * Tᵀ + R.residual a k o = R.target k o :=
  recolor_covariance (R.source_psd k o) (R.target_psd k o) ha

omit [IsProbabilityMeasure P] in
lemma transform_entry_bound {a : ℝ} (ha : 0 < a) (k : Fin N) (o : Ω) (i j : Fin d) :
    ‖R.transform a k o i j‖ ≤ Real.sqrt (R.cap / a) := by
  let T := R.transform a k o
  have h := (trace_recolor_le ha (R.source_psd k o) (R.target_psd k o)).trans
    (div_le_div_of_nonneg_right (R.target_trace k o) ha.le)
  change (T * Tᵀ).trace ≤ _ at h
  rw [trace_mul_transpose] at h
  have hrow : (T i j) ^ 2 ≤ ∑ l, (T i l) ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (T i l)) (Finset.mem_univ j)
  have hsum : (∑ l, (T i l) ^ 2) ≤ ∑ i', ∑ l, (T i' l) ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun l _ => sq_nonneg (T i' l))
      (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖T i j‖ ^ 2 ≤ _
  rw [Real.sq_sqrt (div_nonneg R.cap_nonneg ha.le), Real.norm_eq_abs, sq_abs]
  exact hrow.trans (hsum.trans h)

omit [IsProbabilityMeasure P] in
lemma changed_bound {a : ℝ} (ha : 0 < a) (k : Fin N) (o : Ω) :
    ‖R.changed a k o‖ ≤ Real.sqrt (R.cap / a) * ‖R.step k o‖ :=
  recolor_bound ha (R.source_psd k o) (R.target_psd k o) (R.target_trace k o) (R.step k o)

omit [IsProbabilityMeasure P] in
lemma changed_measurable (a : ℝ) (k : Fin N) :
    @Measurable Ω (Amb d) (R.filtration (k.val + 1)) _ (R.changed a k) :=
  measurable_applyCov
    ((R.transform_measurable a k).mono (R.filtration.mono (Nat.le_succ _)) le_rfl)
    (R.step_measurable k)

omit [IsProbabilityMeasure P] in
lemma changed_memLp {a : ℝ} (ha : 0 < a) (k : Fin N) : MemLp (R.changed a k) 4 P :=
  ((R.step_memLp k).norm.const_mul _).mono'
    ((R.changed_measurable a k).mono (R.filtration.le _) le_rfl).aestronglyMeasurable
    (ae_of_all _ (R.changed_bound ha k))

lemma changed_centered {a : ℝ} (ha : 0 < a) (k : Fin N) (i : Fin d) :
    condExp (R.filtration k.val) P (fun o => R.changed a k o i) =ᵐ[P] 0 :=
  conditional_apply_mean (R.filtration.le k.val) (R.transform_measurable a k)
    (R.transform_entry_bound ha k) ((R.step_memLp k).mono_exponent (by norm_num)) (R.centered k) i

lemma changed_cov {a : ℝ} (ha : 0 < a) (k : Fin N) :
    conditionalCovariance (R.filtration k.val) P (R.changed a k) =ᵐ[P]
      fun o => R.target k o - R.residual a k o := by
  have h := conditional_apply_cov (R.filtration.le k.val) (R.transform_measurable a k)
    (R.transform_entry_bound ha k) (Real.sqrt_nonneg _)
    ((R.step_memLp k).mono_exponent (by norm_num))
  filter_upwards [h, R.source_ae k] with o ho hs
  change conditionalCovariance _ P (fun o => applyCov (R.transform a k o) (R.step k o)) o = _
  rw [ho, ← hs]
  exact eq_sub_of_add_eq (R.transformed_covariance ha k o)

omit [IsProbabilityMeasure P] in
lemma changed_cov_psd {a : ℝ} (ha : 0 < a) (k : Fin N) (o : Ω) :
    (R.target k o - R.residual a k o).PosSemidef := by
  have h := (R.source_psd k o).mul_mul_conjTranspose_same (R.transform a k o)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact (eq_sub_of_add_eq (R.transformed_covariance ha k o)) ▸ h

end MeshRow

end SigmaModel.Bg.GaussCompletion
