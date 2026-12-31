module

public import SigmaModel.Proofs.Spin.Source.ScalarInsertions

/-!
# Covariance replacement with the integrated action residual
L3484–L3487. The same integrated residual envelope supplies each
of the three terms needed in the differentiated tilted expectation.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

theorem scalarCov_scale_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (t : ℝ) (s f : X → ℝ) :
    scalarCov μ (fun z => t * s z) f = t * scalarCov μ s f := by
  unfold scalarCov
  rw [integral_const_mul]
  have he (z : X) : (t * s z - t * ∫ y, s y ∂μ) * f z =
      t * ((s z - ∫ y, s y ∂μ) * f z) := by ring
  simp_rw [he, integral_const_mul]

theorem scalarCov_scale_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (t : ℝ) (s f : X → ℝ) :
    scalarCov μ s (fun z => t * f z) = t * scalarCov μ s f := by
  unfold scalarCov
  rw [← integral_const_mul]
  congr 1
  funext z
  ring

theorem scalarCov_add_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s t f : X → ℝ) (hf : Integrable f μ)
    (hs : Integrable s μ) (ht : Integrable t μ)
    (hsf : Integrable (fun z => s z * f z) μ)
    (htf : Integrable (fun z => t z * f z) μ) :
    scalarCov μ (fun z => s z + t z) f = scalarCov μ s f + scalarCov μ t f := by
  unfold scalarCov
  rw [integral_add hs ht]
  have he (z : X) :
      (s z + t z - ((∫ y, s y ∂μ) + ∫ y, t y ∂μ)) * f z =
      (s z - ∫ y, s y ∂μ) * f z + (t z - ∫ y, t y ∂μ) * f z := by ring
  simp_rw [he]
  apply integral_add
  · simp_rw [sub_mul]
    exact hsf.sub (hf.const_mul _)
  · simp_rw [sub_mul]
    exact htf.sub (hf.const_mul _)

/-- A centered covariance changes by at most the moment of the residual
envelope times one plus the first absolute moment of the test. -/
theorem scalarCov_residual_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W a f : X → ℝ) (R : X → ℝ)
    (hW : Integrable W μ) (ha : Integrable a μ) (hf : Integrable f μ)
    (hWf : Integrable (fun z => W z * f z) μ)
    (haf : Integrable (fun z => a z * f z) μ) (hR : Integrable R μ)
    (hdom₁ : ∀ z, |W z - a z| ≤ R z)
    (hdom₂ : ∀ z, |W z - a z| * |f z| ≤ R z) :
    |scalarCov μ W f - scalarCov μ a f| ≤
      (∫ z, R z ∂μ) * (1 + ∫ z, |f z| ∂μ) := by
  have H := insertion_replacement μ W a f hW ha hf hWf haf
  change ‖scalarCov μ W f - scalarCov μ a f‖ ≤
    (∫ z, |W z - a z| * ‖f z‖ ∂μ) + (∫ z, |W z - a z| ∂μ) *
      (∫ z, ‖f z‖ ∂μ) at H
  rw [Real.norm_eq_abs] at H
  simp only [Real.norm_eq_abs] at H
  have hi₁ := (hW.sub ha).abs
  have hi₂ : Integrable (fun z => |W z - a z| * |f z|) μ := by
    have H' := (hWf.sub haf).abs
    change Integrable (fun z => |W z * f z - a z * f z|) μ at H'
    simpa only [← sub_mul, abs_mul] using H'
  refine H.trans ((add_le_add (integral_mono hi₂ hR hdom₂)
    (mul_le_mul_of_nonneg_right (integral_mono hi₁ hR hdom₁)
      (integral_nonneg fun z => abs_nonneg _))).trans_eq (by ring))

/-- A single residual envelope bounds the three action-covariance substitutions. -/
theorem action_covariance_replacement {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W s a da f df : X → ℝ) (g : ℝ)
    (hW : Integrable W μ) (hs : Integrable s μ)
    (ha : Integrable a μ) (hda : Integrable da μ)
    (hf : Integrable f μ) (hdf : Integrable df μ)
    (hWf : Integrable (fun z => W z * f z) μ)
    (hWdf : Integrable (fun z => W z * df z) μ)
    (hsf : Integrable (fun z => s z * f z) μ)
    (haf : Integrable (fun z => a z * f z) μ)
    (hadf : Integrable (fun z => a z * df z) μ)
    (hdaf : Integrable (fun z => da z * f z) μ)
    (hR : Integrable (fun z => (|W z - g ^ 2 * a z| + |s z - g ^ 2 * da z|) *
      (1 + |f z| + |df z|)) μ) :
    let R := fun z => (|W z - g ^ 2 * a z| + |s z - g ^ 2 * da z|) *
      (1 + |f z| + |df z|)
    |scalarCov μ W f - g ^ 2 * scalarCov μ a f| ≤
        (∫ z, R z ∂μ) * (1 + ∫ z, |f z| ∂μ) ∧
      |scalarCov μ W df - g ^ 2 * scalarCov μ a df| ≤
        (∫ z, R z ∂μ) * (1 + ∫ z, |df z| ∂μ) ∧
      |scalarCov μ s f - g ^ 2 * scalarCov μ da f| ≤
        (∫ z, R z ∂μ) * (1 + ∫ z, |f z| ∂μ) := by
  intro R
  have h₁ (z : X) : |W z - g ^ 2 * a z| ≤ R z := by
    dsimp [R]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (f z), abs_nonneg (df z)]))
  have h₂ (z : X) : |s z - g ^ 2 * da z| ≤ R z := by
    dsimp [R]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (f z), abs_nonneg (df z)]))
  have hf₁ (z : X) : |W z - g ^ 2 * a z| * |f z| ≤ R z := by
    dsimp [R]
    gcongr
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · linarith [abs_nonneg (df z)]
  have hf₂ (z : X) : |W z - g ^ 2 * a z| * |df z| ≤ R z := by
    dsimp [R]
    gcongr
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · linarith [abs_nonneg (f z)]
  have hf₃ (z : X) : |s z - g ^ 2 * da z| * |f z| ≤ R z := by
    dsimp [R]
    gcongr
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · linarith [abs_nonneg (df z)]
  have ha₁ := scalarCov_residual_bound μ W (fun z => g ^ 2 * a z) f R
    hW (ha.const_mul _) hf hWf (by simpa only [mul_assoc] using haf.const_mul (g ^ 2)) hR h₁ hf₁
  have ha₂ := scalarCov_residual_bound μ W (fun z => g ^ 2 * a z) df R
    hW (ha.const_mul _) hdf hWdf (by simpa only [mul_assoc] using hadf.const_mul (g ^ 2)) hR h₁ hf₂
  have ha₃ := scalarCov_residual_bound μ s (fun z => g ^ 2 * da z) f R
    hs (hda.const_mul _) hf hsf (by simpa only [mul_assoc] using hdaf.const_mul (g ^ 2)) hR h₂ hf₃
  simp only [scalarCov_scale_left] at ha₁ ha₂ ha₃
  exact ⟨ha₁, ha₂, ha₃⟩

end SigmaModel.SpinSource
