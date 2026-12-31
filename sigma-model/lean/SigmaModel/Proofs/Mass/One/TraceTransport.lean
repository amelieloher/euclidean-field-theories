module

public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-! # Trace transport between two Hilbert spaces
Cyclicity with two Hilbert–Schmidt factors, as needed at L6230–L6232. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.MassOneTrace

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem matrix_sq (e : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ F)
    (A : E →L[ℂ] F) (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    Summable (fun p : ι × κ => ‖⟪d p.2, A (e p.1)⟫_ℂ‖ ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2
  refine ⟨fun i => (Bg.KernelProof.hasSum_basis_norm_sq d (A (e i))).summable, ?_⟩
  simpa only [fun i => (Bg.KernelProof.hasSum_basis_norm_sq d (A (e i))).tsum_eq]
    using hA

/-- The adjoint preserves square summability over Hilbert bases. -/
theorem hs_adjoint (e : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ F)
    (A : E →L[ℂ] F) (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    Summable (fun j => ‖A.adjoint (d j)‖ ^ 2) := by
  have h := ((Equiv.prodComm κ ι).summable_iff).2 (matrix_sq e d A hA)
  have h' : Summable (fun p : κ × ι => ‖⟪e p.2, A.adjoint (d p.1)⟫_ℂ‖ ^ 2) := by
    refine h.congr fun p => ?_
    change ‖⟪d p.1, A (e p.2)⟫_ℂ‖ ^ 2 = _
    rw [A.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply, norm_star]
  have hs := (summable_prod_of_nonneg (fun p : κ × ι =>
    sq_nonneg ‖⟪e p.2, A.adjoint (d p.1)⟫_ℂ‖)).1 h'
  simpa only [fun j => (Bg.KernelProof.hasSum_basis_norm_sq e (A.adjoint (d j))).tsum_eq]
    using hs.2

omit [CompleteSpace E] [CompleteSpace F] in
/-- Postcomposition by a bounded map preserves square summability. -/
theorem hs_comp_left {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] F) (C : F →L[ℂ] G)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    Summable (fun i => ‖(C ∘L A) (e i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hA.mul_left (‖C‖ ^ 2))
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm (A (e i))) _

/-- Precomposition by a bounded map preserves square summability. -/
theorem hs_comp_right {G τ : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (e : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ F)
    (g : HilbertBasis τ ℂ G) (A : E →L[ℂ] F) (C : G →L[ℂ] E)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    Summable (fun i => ‖(A ∘L C) (g i)‖ ^ 2) := by
  have h := hs_adjoint d g (C.adjoint ∘L A.adjoint)
    (hs_comp_left d A.adjoint C.adjoint (hs_adjoint e d A hA))
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using h

/-- The traces of the two compositions of rectangular Hilbert–Schmidt operators agree. -/
theorem trace_swap (e : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ F)
    (A : F →L[ℂ] E) (B : E →L[ℂ] F)
    (hA : Summable (fun j => ‖A (d j)‖ ^ 2))
    (hB : Summable (fun i => ‖B (e i)‖ ^ 2)) :
    Bg.traceInBasis e (A ∘L B) = Bg.traceInBasis d (B ∘L A) := by
  let f (p : ι × κ) := ⟪e p.1, A (d p.2)⟫_ℂ * ⟪d p.2, B (e p.1)⟫_ℂ
  have hA' := ((Equiv.prodComm ι κ).summable_iff).2 (matrix_sq d e A hA)
  have hB' := matrix_sq e d B hB
  have hf : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((hA'.add hB').div_const 2)
    intro p
    change ‖f p‖ ≤ (‖⟪e p.1, A (d p.2)⟫_ℂ‖ ^ 2 +
      ‖⟪d p.2, B (e p.1)⟫_ℂ‖ ^ 2) / 2
    rw [show ‖f p‖ = ‖⟪e p.1, A (d p.2)⟫_ℂ‖ *
      ‖⟪d p.2, B (e p.1)⟫_ℂ‖ from norm_mul _ _]
    nlinarith [sq_nonneg (‖⟪e p.1, A (d p.2)⟫_ℂ‖ - ‖⟪d p.2, B (e p.1)⟫_ℂ‖)]
  have hl (i : ι) : HasSum (fun j => f (i, j)) ⟪e i, (A ∘L B) (e i)⟫_ℂ := by
    have h := Bg.KernelProof.hasSum_basis_inner d (A.adjoint (e i)) (B (e i))
    change HasSum _ ⟪e i, A (B (e i))⟫_ℂ
    rw [← A.adjoint_inner_left]
    convert h using 1
    funext j
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, RCLike.inner_apply]
    symm
    change ⟪d j, B (e i)⟫_ℂ * (starRingEnd ℂ) ⟪d j, A.adjoint (e i)⟫_ℂ = f (i, j)
    rw [inner_conj_symm, A.adjoint_inner_left]
    exact mul_comm _ _
  have hr (j : κ) : HasSum (fun i => f (i, j)) ⟪d j, (B ∘L A) (d j)⟫_ℂ := by
    have h := Bg.KernelProof.hasSum_basis_inner e (B.adjoint (d j)) (A (d j))
    change HasSum _ ⟪d j, B (A (d j))⟫_ℂ
    rw [← B.adjoint_inner_left]
    convert h using 1
    funext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, RCLike.inner_apply]
    symm
    change ⟪e i, A (d j)⟫_ℂ * (starRingEnd ℂ) ⟪e i, B.adjoint (d j)⟫_ℂ = f (i, j)
    rw [inner_conj_symm, B.adjoint_inner_left]
  exact (hf.of_norm.hasSum.prod_fiberwise hl).tsum_eq.trans
    ((((Equiv.prodComm κ ι).hasSum_iff).2 hf.of_norm.hasSum).prod_fiberwise hr).tsum_eq.symm

end SigmaModel.MassOneTrace
