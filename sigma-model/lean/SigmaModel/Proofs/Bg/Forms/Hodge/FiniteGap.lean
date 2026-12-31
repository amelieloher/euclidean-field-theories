module

public import SigmaModel.Statements.Bg.Forms.Hodge
public import SigmaModel.Proofs.Bg.Forms.Hodge.AreaGap
public import SigmaModel.Proofs.Bg.Forms.Hodge.Density

/-!
# The fixed-volume gradient gap

`FiniteGap` uses the product-area gap and the minimum and maximum of the potential on the
configuration space (paper L213–L226, L4725, L4741).
-/

public section

open Set

namespace SigmaModel.Bg

open FormCalc FiniteGap

theorem FiniteGap.proof : FiniteGap.Stmt := by
  intro 𝕜 _ ι _ n hn U hU ν
  let i : Fin n := ⟨0, by omega⟩
  let q₀ : Sph n := ⟨basisVec i, mem_sphere_zero_iff_norm.mpr (by simp [basisVec])⟩
  let V : Config ι n → ℝ := U ∘ ambient
  have hV : Continuous V := hU.continuous.comp Codifferential.continuous_ambient
  have hnempty : (univ : Set (Config ι n)).Nonempty := ⟨fun _ => q₀, mem_univ _⟩
  obtain ⟨qMin, _, hMin⟩ := isCompact_univ.exists_isMinOn hnempty hV.continuousOn
  obtain ⟨qMax, _, hMax⟩ := isCompact_univ.exists_isMaxOn hnempty hV.continuousOn
  have hd : 0 < (n : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  refine ⟨((n : ℝ) - 1) * Real.exp (V qMin - V qMax), mul_pos hd (Real.exp_pos _), ?_⟩
  intro f T hfT hf
  exact compare hU.continuous hd.le (area_gap hn)
    (isMinOn_univ_iff.mp hMin) (isMaxOn_univ_iff.mp hMax) f T hfT hf

end SigmaModel.Bg
