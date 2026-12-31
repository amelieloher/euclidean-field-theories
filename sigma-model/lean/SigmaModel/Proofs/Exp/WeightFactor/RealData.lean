module

public import SigmaModel.Proofs.Exp.WeightFactor.FixedRegion
public import SigmaModel.Proofs.Exp.WeightFactor.AffineJets

/-! # Erasing the common incoming families in data-dependent factors (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Data-dependent real exponents are independent of the scalar type and the old families. -/
@[expose] noncomputable def realStep (X : StepOn 𝕜 n G G') : StepOn ℝ n G G' :=
  ⟨X.toStepData,X.T,X.T',0,0⟩

theorem realStep_geometry (X : StepOn 𝕜 n G G') : RegionalAgreement X (realStep X) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem realStep_common {X Y : StepOn 𝕜 n G G'} (h : Common X Y) :
    Common (realStep X) (realStep Y) := by
  refine ⟨?_,h.c₀,h.dStar,h.rStar⟩
  rw [h.same]
  rfl

theorem realStep_locExp (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G') :
    (realStep X).locExp s o = X.locExp s o := by
  delta StepOn.locExp StepOn.rowFar StepOn.bondFar StepOn.plaquetteFar StepOn.rowRest StepOn.rowStat
    StepOn.resid
    StepOn.affineAt StepOn.phys StepOn.quad StepOn.coord StepOn.parent StepOn.beyond StepOn.free
    StepOn.edges
  exact rfl

theorem realStep_marked (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    (realStep X).marked s act A = X.marked s act A := by
  delta StepOn.marked StepOn.assigned StepOn.markTests StepOn.affineAt StepOn.coord StepOn.parent
    StepOn.free StepOn.edges StepOn.fixed StepOn.rows StepOn.within StepOn.energyIn StepOn.chosen
  exact rfl

end SigmaModel.WeightFactor
