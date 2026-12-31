module

public import SigmaModel.Proofs.Exp.IntegralBase.EnergyInput

/-! Input-independent energy projections for SelectionIntegralBase, L1437–L1456. -/

public section

namespace SigmaModel.IntegralBase

private theorem output_projections {I J Y H : Type} [Fintype I] [Fintype J]
    [Fintype Y] [Fintype H] {n : ℕ} (D : EnergyData I J Y H n)
    (a : I → ℝ) (g : I → Amb n) (v : Y → Amb n) :
    let E := {D with mask := a, grad := g, obs := v}
    E.C = D.C ∧ E.Z = D.Z ∧ E.N = D.N :=
  ⟨rfl,rfl,rfl⟩

theorem energy_output_projections {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (q' : Config G n) (clip : Bool) (A : G' → Option Lattice) :
    let D := X.energyIn s.B clip s.q s.V (X.chosen A s.q)
    let E := X.energyIn s.B clip q' s.V (X.chosen A q')
    E.C = D.C ∧ E.Z = D.Z ∧ E.N = D.N := by
  intro D E
  have h : E = {D with
      mask := fun e => X.T.mask X.S.rStar X.u q' e
      grad := fun e => X.T.diff q' e
      obs := fun Y => s.V Y - X.chosen A q' Y} := rfl
  exact h.symm ▸ output_projections D _ _ _

end SigmaModel.IntegralBase

