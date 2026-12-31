module

public import SigmaModel.Proofs.Bg.Oper.Kernels.Operator

/-!
# HSKernelAdjoint (L3231–L3234)

Fubini identifies the matrix elements with a single integral, and reflection swaps its variables.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

namespace KernelProof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem memLp_prod_mul {𝕜 : Type*} [NormedField 𝕜] {f : X → 𝕜} {g : Y → 𝕜}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : X × Y => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)

theorem memLp_kernelAdjoint {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    MemLp (kernelAdjoint k) 2 (ν.prod μ) :=
  hk.star.comp_measurePreserving Measure.measurePreserving_swap

theorem inner_kernel {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    {A : OperatorL2 ν →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ ν k A)
    (f : OperatorL2 ν) (g : OperatorL2 μ) :
    ⟪g, A f⟫_ℂ = ∫ p, star (g p.1) * k p * f p.2 ∂μ.prod ν := by
  have hi : Integrable (fun p : X × Y => star (g p.1) * k p * f p.2) (μ.prod ν) := by
    refine (hk.integrable_mul (memLp_prod_mul (Lp.memLp g).star (Lp.memLp f))).congr ?_
    filter_upwards with p
    change k p * (star (g p.1) * f p.2) = star (g p.1) * k p * f p.2
    rw [← mul_assoc, mul_comm (k p)]
  rw [L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hA f] with x hx
  rw [RCLike.inner_apply, hx.2, mul_comm]
  change star (g x) * _ = _
  rw [← integral_const_mul (star (g x)) (fun y => k (x, y) * f y)]
  exact congrArg (fun h : Y → ℂ => ∫ y, h y ∂ν) (funext fun y => (mul_assoc ..).symm)

end KernelProof

open KernelProof in
theorem HSKernelAdjoint.proof : HSKernelAdjoint.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  have hk' := memLp_kernelAdjoint hk
  obtain ⟨B, hB, _⟩ := HSKernelOperator.proof Y X ν μ (kernelAdjoint k) hk'
  suffices B = A.adjoint by simpa only [← this] using hB
  ext g : 1
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, inner_kernel hk hA f g,
    ← inner_conj_symm, inner_kernel hk' hB g f, ← integral_conj,
    ← integral_prod_swap (μ := μ) (ν := ν)]
  apply integral_congr_ae
  filter_upwards with p
  simp [kernelAdjoint, Prod.swap, mul_assoc, mul_left_comm, mul_comm]

end SigmaModel.Bg
