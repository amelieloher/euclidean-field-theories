module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementLine

/-!
# Polynomial dependence of the formal fields (L1904–L1933, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates.ReplacementLine

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ} (L : ReplacementLine I c σ)

private theorem side_pos (L : ReplacementLine I c σ) : 0 < I.grid.side := L.lawful.side_pos

theorem dual_curve : VectorCurve 1 (fun t => (L.input t).dual) :=
  vectorCurve_kernel L.rows'_curve (vectorCurve_const outSpin) (fun t =>
    vector_kernel_summable (uniform_rows' L.rate_pos L.side_pos (L.bound_nonneg t))
      uniform_outSpin (L.data t))

theorem carry_curve : VectorCurve 2 (fun t => (L.input t).carry) :=
  vectorCurve_kernel L.isoM_curve L.dual_curve (fun t =>
    vector_kernel_summable (uniform_isoM L.rate_pos (L.bound_nonneg t))
      (uniform_dual L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))

theorem offset_curve : VectorCurve 2 (fun t => (L.input t).offset) := by
  have hD := vectorCurve_kernel L.rows_curve (vectorCurve_const I.ref) (fun t =>
    vector_kernel_summable (uniform_rows L.rate_pos (L.bound_nonneg t)) uniform_ref (L.data t))
  have hV := vectorCurve_sub (vectorCurve_const (outSpin : G' → FormalVec G G'))
    (vectorCurve_const outSpin)
  exact vectorCurve_sub (vectorCurve_join hD hV) L.carry_curve

theorem mean_curve : VectorCurve 4 (fun t => (L.input t).mean) := by
  have h1 := vectorCurve_kernel (kernelCurve_transpose L.full_curve) L.offset_curve (fun t =>
    vector_kernel_summable (uniform_kernel_transpose (uniform_full L.rate_pos (L.bound_nonneg t)))
      (uniform_offset L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))
  have h2 := vectorCurve_tang (vectorCurve_const I.ref) h1
  have h3 := vectorCurve_kernel L.cov_curve h2 (fun t =>
    vector_kernel_summable (uniform_cov L.rate_pos (L.bound_nonneg t))
      (uniform_tang uniform_ref (uniform_vector_kernel
        (uniform_kernel_transpose (uniform_full L.rate_pos (L.bound_nonneg t)))
        (uniform_offset L.rate_pos L.side_pos (L.bound_nonneg t)))) (L.data t))
  exact vectorCurve_neg (vectorCurve_tang (vectorCurve_const I.ref) h3)

theorem residual_curve : VectorCurve 5 (fun t => (L.input t).residual) :=
  vectorCurve_add (vectorCurve_kernel L.full_curve L.mean_curve (fun t =>
    vector_kernel_summable (uniform_full L.rate_pos (L.bound_nonneg t))
      (uniform_mean L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))) L.offset_curve

theorem chart_curve : VectorCurve 4 (fun t => (L.input t).chart) :=
  vectorCurve_add L.mean_curve (vectorCurve_smul (scalarCurve_const (fun _ => formalG))
    (vectorCurve_tang (vectorCurve_const I.ref) (vectorCurve_const (fun x => legVec (.noise x)))))

theorem fineSpin_curve : VectorCurve 24 (fun t => (L.input t).fineSpin) :=
  vectorCurve_add (vectorCurve_smul (scalarCurve_sqrt (vectorCurve_dot L.chart_curve L.chart_curve))
    (vectorCurve_const I.ref)) L.chart_curve

theorem blockMean_curve : VectorCurve 25 (fun t => (L.input t).blockMean) :=
  vectorCurve_kernel L.avg_curve L.fineSpin_curve (fun t =>
    vector_kernel_summable (uniform_avg L.rate_pos (L.bound_nonneg t))
      (uniform_fineSpin L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))

theorem blockDir_curve : VectorCurve 175 (fun t => (L.input t).blockDir) :=
  vectorCurve_smul (scalarCurve_invSqrt (scalarCurve_sub (scalarCurve_const fun _ => 1)
    (vectorCurve_dot L.blockMean_curve L.blockMean_curve))) L.blockMean_curve

theorem sampleRows_curve : VectorCurve 175 (fun t => Sum.elim
    (kerVec (L.input t).rows (L.input t).fineSpin) (fun Y => outSpin Y - (L.input t).blockDir Y)) :=
  vectorCurve_join (vectorCurve_kernel L.rows_curve L.fineSpin_curve (fun t =>
    vector_kernel_summable (uniform_rows L.rate_pos (L.bound_nonneg t))
      (uniform_fineSpin L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t)))
    (vectorCurve_sub (vectorCurve_const outSpin) L.blockDir_curve)

theorem physical_curve : VectorCurve 175 (fun t => (L.input t).physical) :=
  vectorCurve_sub L.sampleRows_curve L.carry_curve

theorem crossTerm_curve : ScalarCurve 177 (fun t => (L.input t).crossTerm) :=
  vectorCurve_dot L.dual_curve (vectorCurve_sub
    (vectorCurve_kernel (kernelCurve_transpose L.isoM_curve) L.sampleRows_curve (fun t =>
      vector_kernel_summable (uniform_kernel_transpose (uniform_isoM L.rate_pos (L.bound_nonneg t)))
        (uniform_sampleRows L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))) L.dual_curve)

private theorem normalVec_curve : VectorCurve 2 (fun t => kerVec (L.ops t).isoN (L.input t).dual) :=
  vectorCurve_kernel L.isoN_curve L.dual_curve (fun t =>
    vector_kernel_summable (uniform_isoN L.rate_pos L.side_pos (L.bound_nonneg t))
      (uniform_dual L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))

theorem normalTerm_curve : ScalarCurve 4 (fun t => (L.input t).normalTerm) :=
  scalarCurve_real_smul (vectorCurve_dot L.normalVec_curve L.normalVec_curve) (fun _ => 1 / 2)

theorem defectTerm_curve : ScalarCurve 4 (fun t => (L.input t).defectTerm) := by
  have h1 := vectorCurve_kernel (kernelCurve_transpose L.isoM_curve) L.carry_curve (fun t =>
    vector_kernel_summable (uniform_kernel_transpose (uniform_isoM L.rate_pos (L.bound_nonneg t)))
      (uniform_carry L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))
  have h2 := vectorCurve_kernel (kernelCurve_transpose L.isoN_curve) L.normalVec_curve (fun t =>
    vector_kernel_summable
      (uniform_kernel_transpose (uniform_isoN L.rate_pos L.side_pos (L.bound_nonneg t)))
      (uniform_normalVec L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))
  exact scalarCurve_real_smul (vectorCurve_dot L.dual_curve
    (vectorCurve_sub (vectorCurve_sub L.dual_curve h1) h2)) (fun _ => 1 / 2)

theorem area_curve : ScalarCurve 24 (fun t x =>
    formalHalfLog (formalDot ((L.input t).chart x) ((L.input t).chart x))) :=
  scalarCurve_halfLog (vectorCurve_dot L.chart_curve L.chart_curve)

theorem squares_curve : ScalarCurve 350 (fun t h =>
    formalDot ((L.input t).physical h) ((L.input t).physical h) -
    formalDot (kerVec (L.input t).full (L.input t).chart h + (L.input t).offset h)
      (kerVec (L.input t).full (L.input t).chart h + (L.input t).offset h) +
    formalDot ((L.input t).residual h) ((L.input t).residual h)) := by
  have h := vectorCurve_add (vectorCurve_kernel L.full_curve L.chart_curve (fun t =>
    vector_kernel_summable (uniform_full L.rate_pos (L.bound_nonneg t))
      (uniform_chart L.rate_pos L.side_pos (L.bound_nonneg t)) (L.data t))) L.offset_curve
  exact scalarCurve_add (scalarCurve_sub (vectorCurve_dot L.physical_curve L.physical_curve)
    (vectorCurve_dot h h)) (vectorCurve_dot L.residual_curve L.residual_curve)

end SigmaModel.FormalBoundsEstimates.ReplacementLine
