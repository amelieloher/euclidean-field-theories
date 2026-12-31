module

public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Proofs.CondExp.Setup
public import Mathlib.Probability.Moments.Covariance
import YMFlow.Lib.Haar.RJ1
import YMFlow.Lib.Haar.RJ2

/-!
# Statement 9.1 (CondExp): conditional expectations given `U_0`

The proof follows note:1986-1994. The facts used: `Joint.Given` (the law of `U_M` given `U_0 = U` is the
image of the product law `chainFrom M U`, mixed over Wilson's law, the coordinates independent),
`Hinv.PartA` (equivariance of the one-step kernels), `Realise.LocalStmt` (locality) and
`Realise.SymStmt` (translations). The helpers, in `Proofs/CondExp/`:
* `Pi`, `Chain`: independence of functions attached to disjoint sets of points (Fubini, by induction on the
  level) and dependence of `∫ f dP_U` on `U` only through the links in `S`;
* `Dist`, `Local`: distances on tori, locality of `F_j(U_M)` around `ℓ_M j e_4`;
* `Field`, `Kernel`, `Mix`: gauge and translation on fields, equivariance of `kernelFrom0`, mixtures;
* `Fbar`, `Hfun`, `Setup`, `Parts`: `F̄_j`, the extension `ι`, the function `H`, the numerics, and parts (a)-(c).
-/

public section

namespace YMFlow.M1.CondExp

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Joint.Stmt N ε K) → (_root_.YMFlow.Hinv.Stmt N ε K) →
      (_root_.YMFlow.Realise.Stmt N ε K) → _root_.YMFlow.CondExp.Stmt N ε K := by
  intro N ε K hJ hH hR cstar βbar1 hLev β hβ R hR4 hRq hRlt L hL F hF hM
  have S := mkSetup hJ hH hR hLev hβ hR4 hRq hRlt hF hM
  obtain ⟨hmeas, hmem, hgauge, H, hHm, hHmem, hHg, hHeq⟩ := Lib.Haar.part_a S
  refine ⟨?_, hmeas, hmem, hgauge, ⟨H, hHm, hHmem, hHg, hHeq, Lib.Haar.part_a_R S H hHeq⟩, Lib.Haar.part_b S, Lib.Haar.part_c S⟩
  exact Lib.Haar.proj_injOn S.two_h_lt

end YMFlow.M1.CondExp
