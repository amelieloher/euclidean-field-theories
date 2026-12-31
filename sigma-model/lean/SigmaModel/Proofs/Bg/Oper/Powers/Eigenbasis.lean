module

public import SigmaModel.Statements.Bg.Oper.TraceClass

/-!
# TraceEigenbasis (L6570–L6576)

Combine Hilbert bases of the closed eigenspaces, including the null space.
-/

public section

open Module End
open scoped InnerProductSpace

namespace SigmaModel.Bg

private theorem orthogonal_to_eigenspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : Submodule ℂ E} [CompleteSpace S]
    {ι : Type*} (b : HilbertBasis ι ℂ S) {x : E}
    (h : ∀ i, ⟪(b i : E), x⟫_ℂ = 0) : x ∈ Sᗮ := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
  have hb := b.hasSum_orthogonalProjectionOnto x
  simp only [h, zero_smul] at hb
  exact hb.unique (by simp)

theorem TraceEigenbasis.proof : TraceEigenbasis.Stmt := by
  classical
  intro E _ _ _ A hAc hAp
  let S (z : ℂ) := eigenspace A.toLinearMap z
  let completeEigenspace (z : ℂ) : CompleteSpace (S z) :=
    (A.isClosed_eigenspace z).completeSpace_coe
  choose I b hb using fun z : ℂ => exists_hilbertBasis ℂ (S z)
  let v (i : Sigma fun z => I z) : E := b i.1 i.2
  have hv : Orthonormal ℂ v := hAp.isSymmetric.orthogonalFamily_eigenspaces
    |>.orthonormal_sigma_orthonormal (fun z => (b z).orthonormal)
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← A.orthogonalComplement_iSup_eigenspaces_eq_bot hAc hAp.isSymmetric]
    change _ ≤ (⨆ z, S z)ᗮ
    rw [← Submodule.iInf_orthogonal]
    apply le_iInf
    intro z x hx
    apply orthogonal_to_eigenspace (b z)
    intro j
    exact hx _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  let e := HilbertBasis.mkOfOrthogonalEqBot hv htotal
  have he (i) : e i = v i := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv htotal) i
  refine ⟨_, e, fun i => i.1.re, ?_⟩
  intro i
  have hnorm : ‖v i‖ = 1 := hv.1 i
  have hv_ne : v i ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hAi : A (v i) = i.1 • v i := mem_eigenspace_iff.mp (b i.1 i.2).property
  have hμ : HasEigenvalue A.toLinearMap i.1 :=
    hasEigenvalue_of_hasEigenvector ⟨(b i.1 i.2).property, hv_ne⟩
  have hreal := Complex.conj_eq_iff_re.mp (hAp.isSymmetric.conj_eigenvalue_eq_self hμ)
  have hpos : 0 ≤ i.1.re := eigenvalue_nonneg_of_nonneg (hreal.symm ▸ hμ)
    hAp.re_inner_nonneg_right
  have hupper := A.le_opNorm (v i)
  rw [hAi, norm_smul, hnorm, mul_one, mul_one, ← hreal, Complex.norm_real,
    Real.norm_of_nonneg hpos] at hupper
  exact ⟨⟨hpos, hupper⟩, by rw [he, hAi, hreal]⟩

end SigmaModel.Bg

