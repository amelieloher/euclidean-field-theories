module

public import SigmaModel.Defs.Exp.Opened

/-!
# Input-independent energy terms (L1218–L1220), for IntegrandBounded
-/

public section

namespace SigmaModel.IntegrandBounded

private theorem energy_update_C {I J Y H : Type} [Fintype I] [Fintype J]
    [Fintype Y] [Fintype H] {n : ℕ} (D : EnergyData I J Y H n)
    (a : I → ℝ) (g : I → Amb n) (o : Y → Amb n) (f : J) :
    ({D with mask := a, grad := g, obs := o}).C f = D.C f := rfl

private theorem energy_update_Z {I J Y H : Type} [Fintype I] [Fintype J]
    [Fintype Y] [Fintype H] {n : ℕ} (D : EnergyData I J Y H n)
    (a : I → ℝ) (g : I → Amb n) (o : Y → Amb n) (f : J) :
    ({D with mask := a, grad := g, obs := o}).Z f = D.Z f := rfl

private theorem energy_update_N {I J Y H : Type} [Fintype I] [Fintype J]
    [Fintype Y] [Fintype H] {n : ℕ} (D : EnergyData I J Y H n)
    (a : I → ℝ) (g : I → Amb n) (o : Y → Amb n) (h : H) :
    ({D with mask := a, grad := g, obs := o}).N h = D.N h := rfl

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G') (V : Config G' n)

private theorem energyIn_update (c : Bool) (A : G' → Option Lattice) (q : Config G n) :
    X.energyIn B c q V (X.chosen A q) =
      {X.energyIn B c (X.parent V) V (X.chosen A (X.parent V)) with
        mask := fun e => X.T.mask X.S.rStar X.u q e,
        grad := fun e => X.T.diff q e, obs := fun Y => V Y - X.chosen A q Y} := rfl

theorem energyC_const (c : Bool) (A : G' → Option Lattice)
    (f : X.T'.bondsIn B) (q : Config G n) :
    (X.energyIn B c q V (X.chosen A q)).C f =
      (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).C f := by
  rw [energyIn_update X B V c A q, energy_update_C]

theorem energyZ_const (c : Bool) (A : G' → Option Lattice)
    (f : X.T'.bondsIn B) (q : Config G n) :
    (X.energyIn B c q V (X.chosen A q)).Z f =
      (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).Z f := by
  rw [energyIn_update X B V c A q, energy_update_Z]

theorem energyN_const (c : Bool) (A : G' → Option Lattice)
    (h : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) (q : Config G n) :
    (X.energyIn B c q V (X.chosen A q)).N h =
      (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).N h := by
  rw [energyIn_update X B V c A q, energy_update_N]

end SigmaModel.IntegrandBounded
