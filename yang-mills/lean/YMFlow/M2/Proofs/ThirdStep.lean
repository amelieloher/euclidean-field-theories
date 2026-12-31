module

public import YMFlow.M2.Proofs.ThirdStep.Final
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Misc.Misc12

/-!
# l.thirdstep (Lemma 10.5, 10-contraction.tex:141-181)

(i), first claim (`ThirdStep/Final.lean`, `bound`): the domain of the expectations in `Ξ_{m+1}(B)` from
that of `E[D³𝓡_m(A + Z_m)]` (`ThirdStep/Expect.lean`, `ThirdStep/Dom.lean`), and
`Ξ_{m+1}(B) = D³𝓡_{m+1}(B) - J^*E[D³𝓡_m(JB+Z)]` bounded by l.localisation (i) and x.pullback
(`ThirdStep/Pull.lean`). (i), second claim (`ThirdStep/Step2.lean`, `ThirdStep/Step3.lean`,
`ThirdStep/Order.lean`): Steps 2 and 3 of the paper. (ii) (`ThirdStep/Final.lean`, `lipschitz`):
`D³𝓡_{k+1}(B) = Ξ_{k+1}(B) + J_k^*E[D³𝓡_k(J_kB+Z)]`, by (i) and l.smoothing.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ThirdStep

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.M2.Smoothing.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Pullback.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Covariance.Stmt N ε K) →
    (_root_.YMFlow.Uniform.Stmt N ε K) → _root_.YMFlow.M2.ThirdStep.Stmt N ε K := by
  intro N ε K hloc hsm _ hP _ hC hU
  obtain ⟨CF, hset⟩ := Lib.Misc.setup hU hC
  exact ⟨bound hloc hP hU hset, order hloc hsm hP hU hset, lipschitz hloc hsm hP hU hset⟩

end YMFlow.M2.Proofs.ThirdStep
