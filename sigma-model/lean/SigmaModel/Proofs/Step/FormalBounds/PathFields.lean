module

public import SigmaModel.Proofs.Step.FormalBounds.Fields
public import SigmaModel.Proofs.Step.FormalBounds.PathNorm

/-!
# Uniform bounds for the determinant and tangent paths (L1911, L1919–L1920, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {p : BoundParams}

theorem uniform_radial (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformFormalKernel (p := p) (fun d => d.I.radial) := by
  have h := uniform_pair_kernel (uniform_prec hc hB)
    (uniform_pair_smul (uniform_pair_chord (uniform_ref (p := p))) (-1 / 2))
  convert h using 1
  funext d x y
  rw [FormalInput.radial, smul_smul]
  congr 1
  ring

theorem uniform_covRadial (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformFormalKernel (p := p) (fun d => d.I.covRadial) := by
  have h := uniform_formalKernel_comp (uniform_realKernel (uniform_cov hc hB))
    (uniform_radial hc hB)
  convert h using 1
  funext d x y
  simp only [FormalInput.covRadial, formalReal_mul]

theorem uniform_determinant (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformScalar (p := p) fineSite (fun d x => d.I.covRadial x x -
      (1 / 2 : ℝ) • formalSum fun z => d.I.covRadial x z * d.I.covRadial z x) := by
  have h := uniform_covRadial hc hB
  exact uniform_scalar_sub (uniform_formalKernel_diag h)
    (uniform_scalar_smul (uniform_formalKernel_reduce
      (uniform_formalKernel_mul h (uniform_formalKernel_flip h))) (1 / 2))

theorem uniform_mixed (hc : 0 < p.c) (hB : 0 ≤ p.B)
    {U : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) :
    UniformScalar fineSite (fun d => d.I.mixed (U d)) :=
  uniform_formalKernel_reduce (uniform_pair_kernel (uniform_kernel_transpose (uniform_prec hc hB))
    (uniform_pair_dot uniform_ref hU))

private theorem uniform_tangent_inner (hc : 0 < p.c) (hB : 0 ≤ p.B)
    {U : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) :
    UniformScalar fineSite (fun d w => formalSum fun z =>
      d.I.ops.cov w z • d.I.mixed (U d) z -
        formalSum fun w' => d.I.covRadial w w' *
          (d.I.ops.cov w' z • d.I.mixed (U d) z)) := by
  have h := uniform_pair_kernel (uniform_cov hc hB)
    (uniform_pair_right (uniform_mixed hc hB hU))
  have h' := uniform_formalKernel_comp (uniform_covRadial hc hB) h
  exact uniform_formalKernel_reduce (uniform_formalKernel_sub h h')

theorem uniform_tangentForm (hc : 0 < p.c) (hB : 0 ≤ p.B)
    {U : ∀ d : BoundData p, d.X → FormalVec d.X d.X'}
    (hU : UniformVector fineSite U) :
    UniformScalar fineSite (fun d => d.I.tangentForm (U d)) :=
  uniform_formalKernel_reduce (uniform_formalKernel_right
    (uniform_pair_kernel (uniform_prec hc hB) (uniform_pair_dot_reverse hU uniform_ref))
    (uniform_tangent_inner hc hB hU))

end SigmaModel.FormalBoundsEstimates
