module

public import SigmaModel.Proofs.Bg.Oper.Kernels.Adjoint

/-!
# HSKernelProduct (L3231–L3234)

Cauchy–Schwarz bounds the product kernel by the row and column norms. Absolute integrability
against each input vector then gives the composition formula by Fubini.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

namespace KernelProof

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
variable {k : X × Y → ℂ} {l : Y × Z → ℂ}

private theorem productIntegrand_measurable (hk : MemLp k 2 (μ.prod ν))
    (hl : MemLp l 2 (ν.prod ξ)) :
    AEStronglyMeasurable (fun p : (X × Z) × Y => k (p.1.1, p.2) * l (p.2, p.1.2))
      ((μ.prod ξ).prod ν) := by
  have hperm : MeasurePreserving (fun p : (X × Z) × Y => (p.1.1, p.2, p.1.2))
      ((μ.prod ξ).prod ν) (μ.prod (ν.prod ξ)) :=
    ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ ξ ν)
  have hassoc := (measurePreserving_prodAssoc μ ν ξ).symm MeasurableEquiv.prodAssoc
  have hk' := hk.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst.comp (hassoc.comp hperm).quasiMeasurePreserving)
  have hl' := hl.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd.comp hperm.quasiMeasurePreserving)
  exact hk'.mul hl'

private theorem productKernel_bound (hk : MemLp k 2 (μ.prod ν))
    (hl : MemLp l 2 (ν.prod ξ)) :
    ∀ᵐ xz ∂μ.prod ξ, Integrable (fun y => k (xz.1, y) * l (y, xz.2)) ν ∧
      ‖kernelComp ν k l xz‖ ≤ rowNorm ν k xz.1 * rowNorm ν (l ∘ Prod.swap) xz.2 := by
  have hk' := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ξ)).tendsto_ae.eventually
    (ae_row_memLp hk)
  have hl' := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ξ)).tendsto_ae.eventually
    (ae_row_memLp (hl.comp_measurePreserving Measure.measurePreserving_swap))
  filter_upwards [hk', hl'] with xz hx hz
  refine ⟨hx.integrable_mul hz, ?_⟩
  calc
    _ ≤ ∫ y, ‖k (xz.1, y) * l (y, xz.2)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp only [norm_mul]
      simpa only [rowNorm, Function.comp_apply, Prod.swap] using integral_mul_norm_le hx hz

private theorem productKernel_memLp (hk : MemLp k 2 (μ.prod ν))
    (hl : MemLp l 2 (ν.prod ξ)) : MemLp (kernelComp ν k l) 2 (μ.prod ξ) := by
  have hm := (productIntegrand_measurable hk hl).integral_prod_right'
  refine (memLp_prod_mul (rowNorm_memLp hk)
    (rowNorm_memLp (hl.comp_measurePreserving Measure.measurePreserving_swap))).mono hm ?_
  filter_upwards [productKernel_bound hk hl] with p hp
  simpa only [norm_mul, Real.norm_of_nonneg (rowNorm_nonneg _ _)] using hp.2

private theorem weighted_product_integrable {r : Y → ℂ} (hr : MemLp r 2 ν)
    (hl : MemLp l 2 (ν.prod ξ)) (f : OperatorL2 ξ) :
    Integrable (fun yz : Y × Z => r yz.1 * l yz * f yz.2) (ν.prod ξ) := by
  have hm : AEStronglyMeasurable (fun yz : Y × Z => r yz.1 * l yz * f yz.2) (ν.prod ξ) :=
    (hr.aestronglyMeasurable.comp_fst.mul hl.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f).comp_snd
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_row_memLp hl] with y hy
    simpa only [mul_assoc, Pi.mul_apply] using (hy.integrable_mul (Lp.memLp f)).const_mul (r y)
  · refine ((hr.norm.integrable_mul (rowNorm_memLp hl)).mul_const ‖f‖).mono'
      hm.norm.integral_prod_right' ?_
    filter_upwards [ae_row_memLp hl] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, mul_assoc, integral_const_mul, Pi.mul_apply]
    gcongr
    simpa only [rowNorm, ← norm_sq_L2 (Lp.memLp f), Lp.toLp_coeFn,
      Real.sqrt_sq (norm_nonneg _)] using integral_mul_norm_le hy (Lp.memLp f)

private theorem productKernel_represents (hk : MemLp k 2 (μ.prod ν))
    (hl : MemLp l 2 (ν.prod ξ)) {A : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    {B : OperatorL2 ξ →L[ℂ] OperatorL2 ν} (hA : RepresentsKernel μ ν k A)
    (hB : RepresentsKernel ν ξ l B) :
    RepresentsKernel μ ξ (kernelComp ν k l) (A ∘L B) := by
  intro f
  filter_upwards [hA (B f), ae_row_memLp hk, ae_row_memLp (productKernel_memLp hk hl)]
    with x hx hrow hcomp
  refine ⟨hcomp.integrable_mul (Lp.memLp f), ?_⟩
  let F (p : Y × Z) := k (x, p.1) * l p * f p.2
  have hi : Integrable F (ν.prod ξ) := weighted_product_integrable hrow hl f
  change A (B f) x = _
  rw [hx.2]
  calc
    _ = ∫ y, ∫ z, F (y, z) ∂ξ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hB f] with y hy
      rw [hy.2, ← integral_const_mul]
      simp only [F, mul_assoc]
    _ = ∫ p, F p ∂ν.prod ξ := (integral_prod F hi).symm
    _ = ∫ z, kernelComp ν k l (x, z) * f z ∂ξ := by
      rw [integral_prod_symm F hi]
      simp only [F, kernelComp, integral_mul_const]

end KernelProof

open KernelProof in
theorem HSKernelProduct.proof : HSKernelProduct.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA Z _ ξ _ l B hl hB
  exact ⟨(productKernel_bound hk hl).mono fun _ h => h.1,
    productKernel_memLp hk hl, productKernel_represents hk hl hA hB⟩

end SigmaModel.Bg
