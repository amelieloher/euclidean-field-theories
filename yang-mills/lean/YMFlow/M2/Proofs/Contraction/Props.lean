module

public import YMFlow.M2.Proofs.Contraction.Pull
public import YMFlow.Paper.Defs.S6
import YMFlow.Lib.Gaussian.Gaussian06

/-!
# t.contraction: the invariances of forms of degree two

`Q2 F`: symmetric, invariant under translations, point symmetries and conjugation by constants, and
vanishing on gradients. Linear combinations (copied from M2 `Proofs/PertConv/Props.lean` and
`Proofs/PertConv/Lin.lean`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The linear properties of degree two. -/
@[expose] def Q2 (F : Form N 2) : Prop :=
  F.IsSymm ∧ F.TransInv ∧ F.SymInv ∧ F.ConjInv ∧ F.VanishesOnGrad

theorem Q2.sub {F G : Form N 2} (hF : Q2 F) (hG : Q2 G) : Q2 (F - G) := by
  refine ⟨fun σ es X => ?_, fun x es => ?_, fun σ => ?_, fun V es Xs => ?_, fun A i φ => ?_⟩
  · simp only [Pi.sub_apply, sub_apply, hF.1 σ es X, hG.1 σ es X]
  · simp only [Pi.sub_apply, hF.2.1 x es, hG.2.1 x es]
  · have e : Form.pull σ (F - G) = Form.pull σ F - Form.pull σ G := by
      funext es
      simp only [Form.pull, Pi.sub_apply, smul_sub]
    rw [e, hF.2.2.1 σ, hG.2.2.1 σ]
  · simp only [Pi.sub_apply, sub_apply, hF.2.2.2.1 V es Xs, hG.2.2.2.1 V es Xs]
  · rw [Lib.Gaussian.evalFin_sub, hF.2.2.2.2 A i φ, hG.2.2.2.2 A i φ, sub_zero]

end YMFlow.M2.Proofs.Contraction
