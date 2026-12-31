module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# The residual of the graph projection

Proof of `Bg.MinPairResidual`, using the weak equation and cost identity at
L4730–L4735 and the unit-penalty minimum at L5737–L5739.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

theorem MinPairResidual.proof : MinPairResidual.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G _ U
  let m := minPair G U
  have hform := HilbertMiddle.minPair_solves G U
  have hres : HilbertResidual.IsResidual G 1 U m.fst m.snd := by
    constructor
    · rw [RCLike.ofReal_one, one_smul]
      change WithLp.toLp 2 (WithLp.ofLp m) ∈ G
      rw [WithLp.toLp_ofLp]
      exact hform.1
    · intro w hw
      rw [inner_sub_left, sub_eq_iff_eq_add']
      simpa only [RCLike.ofReal_one, one_mul] using (hform.2 w hw).symm
  obtain ⟨hinner, hcost, _⟩ := ResidualValue.proof 𝕜 E F G 1 U m.fst m.snd one_pos hres
  have hnorm : ‖m‖ ^ 2 = HilbertResidual.cost G 1 U := by
    rw [hcost, one_mul, WithLp.prod_norm_sq_eq_of_L2]
  exact ⟨hres, hform, hnorm, hnorm.trans hinner⟩

end SigmaModel.Bg
