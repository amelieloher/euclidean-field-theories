module

public import SigmaModel.Proofs.Step.FormalBounds.UniformKernels

/-!
# Uniform bounds for the formal fields (L1904–L1933, L1962)

Every displayed field is constructed by the local algebra and a bounded
number of applications of exponentially summable kernels.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {p : BoundParams}

theorem uniform_dual (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) coarseRowBase (fun d => d.I.dual) :=
  uniform_vector_kernel (uniform_rows' hc hl hB) uniform_outSpin

theorem uniform_carry (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fullRowBase (fun d => d.I.carry) :=
  uniform_vector_kernel (uniform_isoM hc hB) (uniform_dual hc hl hB)

theorem uniform_offset (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fullRowBase (fun d => d.I.offset) := by
  have hD := uniform_vector_kernel (uniform_rows hc hB) (uniform_ref (p := p))
  have hV := uniform_vector_sub (uniform_outSpin (p := p)) uniform_outSpin
  exact uniform_vector_sub (uniform_vector_join hD hV) (uniform_carry hc hl hB)

theorem uniform_mean (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fineSite (fun d => d.I.mean) :=
  uniform_vector_neg (uniform_tang uniform_ref (uniform_vector_kernel (uniform_cov hc hB)
    (uniform_tang uniform_ref (uniform_vector_kernel
      (uniform_kernel_transpose (uniform_full hc hB)) (uniform_offset hc hl hB)))))

theorem uniform_residual (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fullRowBase (fun d => d.I.residual) :=
  uniform_vector_add (uniform_vector_kernel (uniform_full hc hB) (uniform_mean hc hl hB))
    (uniform_offset hc hl hB)

theorem uniform_chart (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fineSite (fun d => d.I.chart) :=
  uniform_vector_add (uniform_mean hc hl hB)
    (uniform_vector_smul (by simpa only [pow_one] using (uniform_scalar_gpow (s := fineSite) 1))
      (uniform_tang uniform_ref uniform_noise))

theorem uniform_fineSpin (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fineSite (fun d => d.I.fineSpin) := by
  have h := uniform_chart hc hl hB
  exact uniform_vector_add
    (uniform_vector_smul (uniform_sqrt (uniform_dot h h)) uniform_ref) h

theorem uniform_blockMean (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) coarseBase (fun d => d.I.blockMean) :=
  uniform_vector_kernel (uniform_avg hc hB) (uniform_fineSpin hc hl hB)

theorem uniform_blockDir (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) coarseBase (fun d => d.I.blockDir) := by
  have h := uniform_blockMean hc hl hB
  exact uniform_vector_smul (uniform_invSqrt (uniform_scalar_sub uniform_scalar_one
    (uniform_dot h h))) h

theorem uniform_sampleRows (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fullRowBase (fun d => Sum.elim (kerVec d.I.rows d.I.fineSpin)
      (fun Y => outSpin Y - d.I.blockDir Y)) :=
  uniform_vector_join (uniform_vector_kernel (uniform_rows hc hB) (uniform_fineSpin hc hl hB))
    (uniform_vector_sub uniform_outSpin (uniform_blockDir hc hl hB))

theorem uniform_physical (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) fullRowBase (fun d => d.I.physical) :=
  uniform_vector_sub (uniform_sampleRows hc hl hB) (uniform_carry hc hl hB)

theorem uniform_crossTerm (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) coarseRowBase (fun d => d.I.crossTerm) :=
  uniform_dot (uniform_dual hc hl hB) (uniform_vector_sub
    (uniform_vector_kernel (uniform_kernel_transpose (uniform_isoM hc hB))
      (uniform_sampleRows hc hl hB)) (uniform_dual hc hl hB))

theorem uniform_normalVec (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformVector (p := p) normalRowBase (fun d => kerVec d.I.ops.isoN d.I.dual) :=
  uniform_vector_kernel (uniform_isoN hc hl hB) (uniform_dual hc hl hB)

theorem uniform_normalTerm (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) normalRowBase (fun d => d.I.normalTerm) := by
  have h := uniform_normalVec hc hl hB
  exact uniform_scalar_smul (uniform_dot h h) (1 / 2)

theorem uniform_defectTerm (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) coarseRowBase (fun d => d.I.defectTerm) :=
  uniform_scalar_smul (uniform_dot (uniform_dual hc hl hB)
    (uniform_vector_sub (uniform_vector_sub (uniform_dual hc hl hB)
      (uniform_vector_kernel (uniform_kernel_transpose (uniform_isoM hc hB))
        (uniform_carry hc hl hB))) (uniform_vector_kernel
          (uniform_kernel_transpose (uniform_isoN hc hl hB)) (uniform_normalVec hc hl hB)))) (1 / 2)

theorem uniform_area (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) fineSite (fun d x =>
      formalHalfLog (formalDot (d.I.chart x) (d.I.chart x))) :=
  uniform_halfLog (uniform_dot (uniform_chart hc hl hB) (uniform_chart hc hl hB))

theorem uniform_squares (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) fullRowBase (fun d h =>
      formalDot (d.I.physical h) (d.I.physical h) -
      formalDot (kerVec d.I.full d.I.chart h + d.I.offset h)
        (kerVec d.I.full d.I.chart h + d.I.offset h) +
      formalDot (d.I.residual h) (d.I.residual h)) := by
  have hp := uniform_physical hc hl hB
  have hr := uniform_residual hc hl hB
  have h := uniform_vector_add (uniform_vector_kernel (uniform_full hc hB)
    (uniform_chart hc hl hB)) (uniform_offset hc hl hB)
  exact uniform_scalar_add (uniform_scalar_sub (uniform_dot hp hp) (uniform_dot h h))
    (uniform_dot hr hr)

end SigmaModel.FormalBoundsEstimates
