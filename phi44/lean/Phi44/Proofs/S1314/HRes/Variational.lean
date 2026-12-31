module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The complex coercive variational equation

Riesz representation turns the bounded form into a linear operator.
Coercivity gives a closed range with trivial orthogonal complement.
-/

noncomputable section

open InnerProductSpace
open scoped ComplexConjugate

namespace Phi44.Proofs.HRes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A complex bounded coercive sesquilinear form represents every continuous test functional. -/
public theorem hres_variational (B : E →L⋆[ℂ] E →L[ℂ] ℂ)
    {c : ℝ} (hc : 0 < c) (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re)
    (F : E →L[ℂ] ℂ) : ∃! u, ∀ v, B u v = F v := by
  let A := continuousLinearMapOfBilin B
  have rep (u v : E) : inner ℂ (A u) v = B u v :=
    continuousLinearMapOfBilin_apply B u v
  have lower (u : E) : c * ‖u‖ ≤ ‖A u‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
    rw [mul_assoc, ← sq]
    exact (hB u).trans ((Complex.re_le_norm _).trans
      (by rw [← rep]; exact norm_inner_le_norm _ _))
  have anti : AntilipschitzWith c⁻¹.toNNReal A := by
    apply A.antilipschitz_of_bound
    intro u
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact lower u
  have hrange : IsClosed (A.range : Set E) :=
    anti.isClosed_range A.uniformContinuous
  have : CompleteSpace A.range := hrange.completeSpace_coe
  have hbot : A.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz0 : c * ‖z‖ ^ 2 ≤ 0 := by
      have h := hB z
      rw [← rep, A.range.inner_right_of_mem_orthogonal (show A z ∈ A.range from ⟨z, rfl⟩) hz,
        Complex.zero_re] at h
      exact h
    by_contra hn
    exact (not_lt_of_ge hz0) (mul_pos hc (pow_pos (norm_pos_iff.mpr hn) _))
  have htop : A.range = ⊤ := by
    rw [← A.range.orthogonal_orthogonal, hbot]
    simp
  let f := (toDual ℂ E).symm F
  have hf : f ∈ A.range := by rw [htop]; exact Submodule.mem_top
  obtain ⟨u, hu⟩ := hf
  change A u = f at hu
  have hu' (v : E) : B u v = F v := by
    rw [← rep, hu, toDual_symm_apply]
  refine ⟨u, hu', fun w hw => anti.injective ?_⟩
  apply ext_inner_right ℂ
  intro v
  rw [rep, rep, hw, hu']

end Phi44.Proofs.HRes
