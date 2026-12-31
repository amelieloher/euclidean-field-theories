module

public import YMFlow.M2.Proofs.ChangeVariables.Kb
public import YMFlow.Lib.SUChart.SUChart04

/-!
# l.changevariables: the algebra of `𝒞`, `𝒥`, `K` (11:170, 11:328-330)

With `𝒞⁻¹ = I*(K̃ + Q'*Q')I`, `𝒥 = I𝒞I*Q'*`, `K = 1 - Q'𝒥` and `𝒥* = Q'I𝒞I*` (`𝒞* = 𝒞`):
`I*K̃𝒥 = I*Q'*K`, `𝒥*K̃I = KQ'I` and `𝒥*K̃𝒥 + K² = K`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow

variable {F Cb C1 : Type} [Fintype F] [Fintype Cb] [Fintype C1] [DecidableEq F] [DecidableEq Cb] [DecidableEq C1]
  {I : TKernel Cb F} {Is : TKernel F Cb} {Kt : TKernel Cb Cb} {Q : TKernel C1 Cb} {Qa : TKernel Cb C1}
  {C Ci : TKernel F F} {J : TKernel Cb C1} {K : TKernel C1 C1}
  [KBK I] [KBK Is] [KBK Kt] [KBK Q] [KBK Qa] [KBK C] [KBK Ci] [KBK J] [KBK K]

omit [DecidableEq Cb] [DecidableEq C1] [KBK J] [KBK K] in
theorem core_e (hCi : Ci = Is.mul ((Kt + Qa.mul Q).mul I)) (h1 : Ci.mul C = TKernel.one)
    (hJ : J = I.mul (C.mul (Is.mul Qa))) : Is.mul ((Kt + Qa.mul Q).mul J) = Is.mul Qa := by
  rw [hJ, ← mul_assoc' (Kt + Qa.mul Q) I, ← mul_assoc' Is, ← hCi, ← mul_assoc', h1, one_mul']

omit [DecidableEq Cb] [KBK K] in
/-- The entry `(1,3)`: `I*K̃𝒥 - I*Q'*K = 0`. -/
theorem core13 (hCi : Ci = Is.mul ((Kt + Qa.mul Q).mul I)) (h1 : Ci.mul C = TKernel.one)
    (hJ : J = I.mul (C.mul (Is.mul Qa))) (hK : K = TKernel.one - Q.mul J) :
    Is.mul (Kt.mul J) - Is.mul (Qa.mul K) = 0 := by
  have e := core_e hCi h1 hJ
  rw [add_mul', mul_add'] at e
  rw [hK, mul_sub', mul_one', mul_sub', ← e, mul_assoc' Qa Q J]
  abel

omit [DecidableEq F] [DecidableEq Cb] [DecidableEq C1] [KBK Ci] [KBK J] [KBK K] in
theorem core_e2 (hJ : J = I.mul (C.mul (Is.mul Qa))) {ρ : Type} (Y : TKernel Cb ρ) [KBK Y] :
    (Q.mul J).mul (Q.mul Y) = (Q.mul (I.mul (C.mul Is))).mul ((Qa.mul Q).mul Y) := by
  rw [hJ]; simp only [mul_assoc']

omit [DecidableEq Cb] [KBK Ci] [KBK K] in
/-- The entry `(3,1)`: `𝒥*K̃I - KQ'I = 0`. -/
theorem core31 (hCi : Ci = Is.mul ((Kt + Qa.mul Q).mul I)) (h2 : C.mul Ci = TKernel.one)
    (hJ : J = I.mul (C.mul (Is.mul Qa))) (hK : K = TKernel.one - Q.mul J) :
    (Q.mul (I.mul (C.mul Is))).mul (Kt.mul I) - K.mul (Q.mul I) = 0 := by
  have e : (Q.mul (I.mul (C.mul Is))).mul ((Kt + Qa.mul Q).mul I) = Q.mul I := by
    rw [mul_assoc', mul_assoc', mul_assoc', ← hCi, h2, mul_one']
  rw [add_mul', mul_add'] at e
  rw [hK, sub_mul', one_mul', core_e2 hJ, ← e]
  abel

omit [DecidableEq Cb] [KBK K] in
/-- The entry `(3,3)`: `𝒥*K̃𝒥 + K² = K`. -/
theorem core33 (hCi : Ci = Is.mul ((Kt + Qa.mul Q).mul I)) (h1 : Ci.mul C = TKernel.one)
    (hJ : J = I.mul (C.mul (Is.mul Qa))) (hK : K = TKernel.one - Q.mul J) :
    (Q.mul (I.mul (C.mul Is))).mul (Kt.mul J) + K.mul K = K := by
  have e : (Q.mul (I.mul (C.mul Is))).mul ((Kt + Qa.mul Q).mul J) = Q.mul J := by
    rw [mul_assoc', mul_assoc', mul_assoc', core_e hCi h1 hJ, hJ]
  rw [add_mul', mul_add'] at e
  have hK' := hK
  rw [hK', mul_sub', mul_one', sub_mul', one_mul', core_e2 hJ, ← hK, ← e]
  abel

omit [Fintype Cb] [Fintype C1] [DecidableEq Cb] [DecidableEq C1] [KBK I] [KBK Is] [KBK Kt] [KBK Q] [KBK Qa]
  [KBK J] [KBK K] in
/-- `𝒞* = 𝒞` for the inverse of a self-adjoint `𝒞⁻¹`. -/
theorem adj_inv (hCa : Ci.adj = Ci) (h1 : Ci.mul C = TKernel.one) [KBK C.adj] :
    C.adj = C := by
  have e : C.adj.mul Ci = TKernel.one := by
    rw [← hCa, ← YMFlow.Lib.SUChart.adj_mul, h1, YMFlow.Lib.Misc.adj_one]
  rw [← mul_one' C.adj, ← h1, ← mul_assoc', e, one_mul']

end YMFlow.M2.Proofs.ChangeVariables
