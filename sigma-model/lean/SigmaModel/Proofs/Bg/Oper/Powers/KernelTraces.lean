module

public import SigmaModel.Proofs.Bg.Oper.Powers.KernelPowers
public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-!
# TraceTwistedPowers and HSInsertionKernel

The shifted trace (L7163–L7191) and the trace with two multiplication operators
(L6219–L6233, L6561–L6578, L7813–L7818) come from the pairing of two
Hilbert–Schmidt operators.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem trace_mul_of_kernels {k l : X × X → ℂ}
    {A B : OperatorL2 μ →L[ℂ] OperatorL2 μ} (hk : MemLp k 2 (μ.prod μ))
    (hl : MemLp l 2 (μ.prod μ)) (hA : RepresentsKernel μ μ k A)
    (hB : RepresentsKernel μ μ l B) {ι : Type*} (e : HilbertBasis ι ℂ (OperatorL2 μ)) :
    Summable (fun i => ⟪e i, (A * B) (e i)⟫_ℂ) ∧
    Integrable (fun p : X × X => k p * l p.swap) (μ.prod μ) ∧
    traceInBasis e (A * B) = ∫ p : X × X, k p * l p.swap ∂μ.prod μ := by
  have hA' := HSKernelAdjoint.proof X X μ μ k hk A hA
  have hp := HSKernelPairing.proof X X μ μ (kernelAdjoint k)
    (KernelProof.memLp_kernelAdjoint hk) A.adjoint hA' l B hl hB ι e
  have hinner (i : ι) : ⟪A.adjoint (e i), B (e i)⟫_ℂ = ⟪e i, (A * B) (e i)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
  have hstar (p : X × X) : star (kernelAdjoint k p) = k p.swap := star_star _
  refine ⟨by simpa only [hinner] using hp.2.1, ?_, ?_⟩
  · simpa only [Function.comp_def, hstar, Prod.swap_swap] using hp.1.swap
  · calc
      _ = ∫ p : X × X, k p.swap * l p ∂μ.prod μ := by
        simpa only [hsPair, traceInBasis, hinner, hstar] using hp.2.2.1
      _ = _ := by
        simpa only [Prod.swap_swap] using
          (integral_prod_swap (μ := μ) (ν := μ) (fun p : X × X => k p.swap * l p)).symm

omit [SigmaFinite μ] in
private theorem represents_shifted_kernel {k : X × X → ℂ}
    {A U : OperatorL2 μ →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ μ k A)
    {σ : X ≃ᵐ X} (hσ : MeasurePreserving σ μ μ)
    (hU : ∀ f, U f =ᵐ[μ] fun x => f (σ x)) :
    RepresentsKernel μ μ (fun p => k (p.1, σ.symm p.2)) (A * U) := by
  intro f
  filter_upwards [hA (U f)] with x hx
  let g (y : X) := k (x, σ.symm y) * f y
  have hg : (fun y => k (x, y) * U f y) =ᵐ[μ] g ∘ σ := by
    filter_upwards [hU f] with y hy
    simp only [Function.comp_apply, g, MeasurableEquiv.symm_apply_apply, hy]
  refine ⟨(hσ.integrable_comp_emb σ.measurableEmbedding).mp (hx.1.congr hg), ?_⟩
  change A (U f) x = ∫ y, g y ∂μ
  rw [hx.2, integral_congr_ae hg]
  exact hσ.integral_comp' g

omit [SigmaFinite μ] in
private theorem represents_inserted_kernel {k : X × X → ℂ}
    {A MV MW : OperatorL2 μ →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ μ k A)
    {V W : X → ℂ} (hV : ∀ f, MV f =ᵐ[μ] fun x => V x * f x)
    (hW : ∀ f, MW f =ᵐ[μ] fun x => W x * f x) :
    RepresentsKernel μ μ (fun p => V p.1 * k p * W p.2) (MV * A * MW) := by
  intro f
  filter_upwards [hA (MW f), hV (A (MW f))] with x hx hxV
  have hg : (fun y => V x * (k (x, y) * MW f y)) =ᵐ[μ]
      fun y => (V x * k (x, y) * W y) * f y := by
    filter_upwards [hW f] with y hy
    simp only [hy, mul_assoc]
  refine ⟨(hx.1.const_mul (V x)).congr hg, ?_⟩
  change MV (A (MW f)) x = ∫ y, (V x * k (x, y) * W y) * f y ∂μ
  rw [hxV, hx.2, ← integral_const_mul]
  exact integral_congr_ae hg

end Pairing

theorem TraceTwistedPowers.proof : TraceTwistedPowers.Stmt := by
  intro X _ _ _ _ _ μ _ k hk A hA ι e σ hσ U hU m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  have hp := TraceIteratedKernel.proof X μ k hk A hA (j + 1) (by omega)
  have hq := TraceIteratedKernel.proof X μ k hk A hA (j + 2) (by omega)
  let l (p : X × X) := k (p.1, σ.symm p.2)
  have hrep : RepresentsKernel μ μ l (A * U) := represents_shifted_kernel hA hσ hU
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hl : MemLp l 2 (μ.prod μ) := OperatorPowers.memLp_of_measurable_bounded
    (hk.measurable.comp (measurable_fst.prodMk (σ.symm.measurable.comp measurable_snd)))
    (fun p => hC (p.1, σ.symm p.2) (Set.mem_univ _))
  have ht := trace_mul_of_kernels hp.2.1 hl hp.2.2 hrep e
  have hmul : A ^ (j + 2) * U = A ^ (j + 1) * (A * U) := by
    rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ, mul_assoc]
  have hdiag : Integrable (fun x => kernelPow μ k (j + 2) (x, σ.symm x)) μ := by
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hq.1.continuousOn
    exact Integrable.of_bound
      (hq.1.measurable.comp (measurable_id.prodMk σ.symm.measurable)).aestronglyMeasurable
      D (Filter.Eventually.of_forall (fun x => hD (x, σ.symm x) (Set.mem_univ _)))
  rw [hmul]
  refine ⟨ht.1, hdiag, ht.2.2.trans ?_⟩
  rw [integral_prod _ ht.2.1]
  rfl

theorem HSInsertionKernel.proof : HSInsertionKernel.Stmt := by
  intro X _ _ _ _ _ μ _ k hk A hA V W C hV hW hVC hWC MV MW hMV hMW ι e a b ha hb
  have hp := TraceIteratedKernel.proof X μ k hk A hA a ha
  have hq := TraceIteratedKernel.proof X μ k hk A hA b hb
  let l (p : X × X) := V p.1 * kernelPow μ k a p * W p.2
  have hrep : RepresentsKernel μ μ l (MV * A ^ a * MW) :=
    represents_inserted_kernel hp.2.2 hMV hMW
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hp.1.continuousOn
  have hl : MemLp l 2 (μ.prod μ) := by
    refine OperatorPowers.memLp_of_measurable_bounded (C := max C 0 * max D 0 * max C 0)
      (((hV.comp measurable_fst).mul hp.1.measurable).mul (hW.comp measurable_snd)) ?_
    intro p
    simp only [l, norm_mul]
    gcongr
    · exact (hVC p.1).trans (le_max_left _ _)
    · exact (hD p (Set.mem_univ _)).trans (le_max_left _ _)
    · exact (hWC p.2).trans (le_max_left _ _)
  exact trace_mul_of_kernels hl hq.2.1 hrep hq.2.2 e

end SigmaModel.Bg

