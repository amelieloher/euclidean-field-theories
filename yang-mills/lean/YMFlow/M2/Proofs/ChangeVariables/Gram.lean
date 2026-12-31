module

public import YMFlow.M2.Proofs.ChangeVariables.JacB

/-!
# l.changevariables: the Gram form `𝒜*(K̃ ⊕ 1)𝒜` by blocks

For `𝒜 = [[u₁, u₂, u₃], [v₁, v₂, v₃]]` from triples to pairs and `a_i = u_i*`, `b_i = v_i*`, the entries of
`𝒜*(P ⊕ 1)𝒜` are `a_i P u_j + b_i v_j`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.Resolvent (tkernel_zero_mul)

set_option synthInstance.maxSize 4096

variable {ι ι' κ1 κ2 κ3 : Type} [Fintype ι] [Fintype ι'] [Fintype κ1] [Fintype κ2] [Fintype κ3]
  [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3]

omit [Fintype ι] [Fintype ι'] [Fintype κ1] [Fintype κ2] [Fintype κ3] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3] in
theorem fromCols_fromRows {ρ ρ' : Type} (a : TKernel ι ρ) (b : TKernel ι' ρ) (c : TKernel ι ρ')
    (d : TKernel ι' ρ') :
    TKernel.fromCols (TKernel.fromRows a b) (TKernel.fromRows c d) =
      TKernel.fromRows (TKernel.fromCols a c) (TKernel.fromCols b d) := by
  funext n y y'; ext (i | i) (j | j) <;> simp [TKernel.fromRows, TKernel.fromCols]

omit [DecidableEq ι] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3] in
theorem gram3 (P : TKernel ι ι) (u1 : TKernel ι κ1) (u2 : TKernel ι κ2) (u3 : TKernel ι κ3)
    (v1 : TKernel ι' κ1) (v2 : TKernel ι' κ2) (v3 : TKernel ι' κ3) (a1 : TKernel κ1 ι) (a2 : TKernel κ2 ι)
    (a3 : TKernel κ3 ι) (b1 : TKernel κ1 ι') (b2 : TKernel κ2 ι') (b3 : TKernel κ3 ι') [KBK P] [KBK u1] [KBK u2]
    [KBK u3] [KBK v1] [KBK v2] [KBK v3] [KBK a1] [KBK a2] [KBK a3] [KBK b1] [KBK b2] [KBK b3] :
    (TKernel.fromCols (TKernel.fromRows a1 (TKernel.fromRows a2 a3))
        (TKernel.fromRows b1 (TKernel.fromRows b2 b3))).mul
      ((M2.tkSum P TKernel.one).mul (TKernel.fromRows (TKernel.fromCols u1 (TKernel.fromCols u2 u3))
        (TKernel.fromCols v1 (TKernel.fromCols v2 v3)))) =
    TKernel.fromRows
      (TKernel.fromCols (a1.mul (P.mul u1) + b1.mul v1)
        (TKernel.fromCols (a1.mul (P.mul u2) + b1.mul v2) (a1.mul (P.mul u3) + b1.mul v3)))
      (TKernel.fromRows
        (TKernel.fromCols (a2.mul (P.mul u1) + b2.mul v1)
          (TKernel.fromCols (a2.mul (P.mul u2) + b2.mul v2) (a2.mul (P.mul u3) + b2.mul v3)))
        (TKernel.fromCols (a3.mul (P.mul u1) + b3.mul v1)
          (TKernel.fromCols (a3.mul (P.mul u2) + b3.mul v2) (a3.mul (P.mul u3) + b3.mul v3)))) := by
  simp only [tkSum_eq, fromRows_mul', fromCols_mul_fromRows', mul_fromCols', tkernel_zero_mul, one_mul', add_zero,
    zero_add, ← fromCols_add, fromCols_fromRows]

end YMFlow.M2.Proofs.ChangeVariables
