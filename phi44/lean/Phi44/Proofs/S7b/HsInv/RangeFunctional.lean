module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The functional on the range of a bounded-below operator

The inverse on the range defines a bounded functional there. Hahn–Banach
and Riesz representation give a solution to the adjoint equation.
-/

open scoped RealInnerProductSpace

namespace Phi44.Proofs

public theorem exists_inner_eq_of_boundedBelow
    {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T A : E →ₗ[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v, ‖A v‖ ≤ C * ‖T v‖) (f : H) :
    ∃ u : H, (∀ v, ⟪u, T v⟫ = ⟪f, A v⟫) ∧ ‖u‖ ≤ C * ‖f‖ := by
  let L : E →ₗ[ℝ] ℝ := ((innerSL ℝ f).toLinearMap).comp A
  have hL (v : E) : ‖L v‖ ≤ (C * ‖f‖) * ‖T v‖ := calc
    ‖L v‖ ≤ ‖f‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (C * ‖T v‖) := mul_le_mul_of_nonneg_left (hbound v) (norm_nonneg _)
    _ = _ := by ring
  have hk : LinearMap.ker T ≤ LinearMap.ker L := by
    intro v hv
    have hz : T v = 0 := LinearMap.mem_ker.mp hv
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa only [hz, norm_zero, mul_zero] using hL v))
  let liftL : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ L hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hLift (v : E) : liftL (T.rangeRestrict v) = L v := by
    change (LinearMap.ker T).liftQ L hk (T.quotKerEquivRange.symm (T.rangeRestrict v)) = _
    rw [show T.rangeRestrict v = T.quotKerEquivRange (Submodule.Quotient.mk v) from rfl,
      LinearEquiv.symm_apply_apply]
    rfl
  have hB (w : LinearMap.range T) : ‖liftL w‖ ≤ (C * ‖f‖) * ‖w‖ := by
    obtain ⟨v, hv⟩ := w.property
    have hw : w = T.rangeRestrict v := Subtype.ext hv.symm
    rw [hw, hLift]
    exact hL v
  let g := liftL.mkContinuous (C * ‖f‖) hB
  have hg : ‖g‖ ≤ C * ‖f‖ := liftL.mkContinuous_norm_le (mul_nonneg hC (norm_nonneg _)) hB
  obtain ⟨ell, he, hn⟩ := exists_extension_norm_eq (LinearMap.range T) g
  let u := (InnerProductSpace.toDual ℝ H).symm ell
  refine ⟨u, fun v => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    exact (he (T.rangeRestrict v)).trans (hLift v)
  · change ‖(InnerProductSpace.toDual ℝ H).symm ell‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, hn]
    exact hg

end Phi44.Proofs
