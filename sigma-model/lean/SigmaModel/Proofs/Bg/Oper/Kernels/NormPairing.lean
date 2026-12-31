module

public import SigmaModel.Proofs.Bg.Oper.Kernels.ProductBasis

/-!
# HSKernelNorm and HSKernelPairing (L2779, L3231–L3234, L7297–L7300)

Apply Parseval on the product basis and sum over the output basis before the input basis.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

namespace KernelProof

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hasSum_basis_inner (e : HilbertBasis ι ℂ E) (f g : E) :
    HasSum (fun i => ⟪e.repr f i, e.repr g i⟫_ℂ) ⟪f, g⟫_ℂ := by
  simpa only [e.repr.inner_map_map] using lp.hasSum_inner (𝕜 := ℂ) (e.repr f) (e.repr g)

omit [InnerProductSpace ℂ E] in
theorem hasSum_lp_norm_sq (f : lp (fun _ : ι => E) 2) :
    HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem hasSum_basis_norm_sq (e : HilbertBasis ι ℂ E) (f : E) :
    HasSum (fun i => ‖⟪e i, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [e.repr_apply_apply, e.repr.norm_map] using hasSum_lp_norm_sq (e.repr f)

private theorem kernelPair_hasSum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {k l : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) (hl : MemLp l 2 (μ.prod ν))
    {A B : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ν k A) (hB : RepresentsKernel μ ν l B)
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) :
    HasSum (fun i => ⟪A (e i), B (e i)⟫_ℂ) (∫ p, star (k p) * l p ∂μ.prod ν) := by
  obtain ⟨κ, d, _⟩ := exists_hilbertBasis ℂ (OperatorL2 μ)
  let b := kernelProductBasis d e
  have h := hasSum_basis_inner b (hk.toLp k) (hl.toLp l)
  have hb (p : ι × κ) (f : X × Y → ℂ) (hf : MemLp f 2 (μ.prod ν))
      (C : OperatorL2 ν →L[ℂ] OperatorL2 μ) (hC : RepresentsKernel μ ν f C) :
      b.repr (hf.toLp f) p = d.repr (C (e p.1)) p.2 := by
    simp only [HilbertBasis.repr_apply_apply, b, kernelProductBasis_coefficient d e hf hC]
  simp only [hb _ _ hk A hA, hb _ _ hl B hB] at h
  have hm := h.prod_fiberwise (fun i => hasSum_basis_inner d (A (e i)) (B (e i)))
  convert hm using 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp, hl.coeFn_toLp] with p hp hq
  rw [hp, hq, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private theorem kernelNorm_hasSum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    {A : OperatorL2 ν →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ ν k A)
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) :
    HasSum (fun i => ‖A (e i)‖ ^ 2) (∫ p, ‖k p‖ ^ 2 ∂μ.prod ν) := by
  obtain ⟨κ, d, _⟩ := exists_hilbertBasis ℂ (OperatorL2 μ)
  have h := hasSum_basis_norm_sq (kernelProductBasis d e) (hk.toLp k)
  simp only [kernelProductBasis_coefficient d e hk hA, norm_sq_L2 hk] at h
  exact h.prod_fiberwise (fun i => hasSum_basis_norm_sq d (A (e i)))

private theorem lp_inner_bound (f g : lp (fun _ : ι => E) 2) :
    ‖∑' i, ⟪f i, g i⟫_ℂ‖ ^ 2 ≤ (∑' i, ‖f i‖ ^ 2) * ∑' i, ‖g i‖ ^ 2 := by
  rw [(lp.hasSum_inner f g).tsum_eq, (hasSum_lp_norm_sq f).tsum_eq,
    (hasSum_lp_norm_sq g).tsum_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end KernelProof

open KernelProof in
theorem HSKernelNorm.proof : HSKernelNorm.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA ι e
  have h := kernelNorm_hasSum hk hA e
  exact ⟨h.summable, h.tsum_eq⟩

open KernelProof in
theorem HSKernelPairing.proof : HSKernelPairing.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA l B hl hB ι e
  have h := kernelPair_hasSum hk hl hA hB e
  refine ⟨hk.star.integrable_mul hl, h.summable, h.tsum_eq, ?_⟩
  let a : lp (fun _ : ι => OperatorL2 μ) 2 :=
    ⟨fun i => A (e i), memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (kernelNorm_hasSum hk hA e).summable)⟩
  let b : lp (fun _ : ι => OperatorL2 μ) 2 :=
    ⟨fun i => B (e i), memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (kernelNorm_hasSum hl hB e).summable)⟩
  exact lp_inner_bound a b

end SigmaModel.Bg
