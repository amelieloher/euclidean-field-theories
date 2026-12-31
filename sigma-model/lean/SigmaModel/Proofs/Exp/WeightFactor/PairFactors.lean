module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkActual
public import SigmaModel.Proofs.Exp.WeightFactor.FactorBounds
public import SigmaModel.Proofs.Exp.WeightFactor.MarkedActual

/-! # Common sampled factor context on the fixed selection (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical IntegralBase
open scoped Matrix

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- All old families, geometric tests and local domains for the given nearby pair. -/
structure PairFactors (p : PairParameters n G G') (C : Finset (StepLabel G G'))
    (D Dw : ℝ) (𝕜 : Type) [RCLike 𝕜] where
  X : StepOn 𝕜 n G G'
  Y : StepOn 𝕜 n G G'
  data : p.Data
  realX : realStep X = data.X
  realY : realStep Y = data.Y
  common : Common X Y
  region : p.region = Y.selections.support C
  marks : p.marks = StepOn.patternOf C
  boundsX : FactorBounds X D
  boundsY : FactorBounds Y D
  planeX : IsWindowPrecision ((data.X.cutO.fold Periods.plane Periods.plane).gram
    Periods.plane.step data.X.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ data.X.range
  planeY : IsWindowPrecision ((data.Y.cutO.fold Periods.plane Periods.plane).gram
    Periods.plane.step data.Y.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ data.Y.range
  walkX : ∀ V q, Y.GoodOutput C V → ∀ k o P i,
    (k = .res ∨ ∃ j, k = .mat j) → StepLabel.term k o P i ∈ C →
    ∀ R ∈ P.powerset, RegionalWalk data.X ⟨p.region,p.marks,V,q⟩ R Dw
  walkY : ∀ V q, Y.GoodOutput C V → ∀ k o P i,
    (k = .res ∨ ∃ j, k = .mat j) → StepLabel.term k o P i ∈ C →
    ∀ R ∈ P.powerset, RegionalWalk data.Y ⟨p.region,p.marks,V,q⟩ R Dw
  markedX : ∀ V q act choice, Y.GoodOutput C V → ¬ hasOutput p.marks →
    (∀ y k, choice y = some k → k ∈ X.g.block) →
    JetAt 8 X.u' (fun W => X.marked ⟨p.region,p.marks,W,q⟩ act choice) V 1
  markedY : ∀ V q act choice, Y.GoodOutput C V → ¬ hasOutput p.marks →
    (∀ y k, choice y = some k → k ∈ Y.g.block) →
    JetAt 8 Y.u' (fun W => Y.marked ⟨p.region,p.marks,W,q⟩ act choice) V 1

namespace PairFactors

variable {p : PairParameters n G G'} {C : Finset (StepLabel G G')} {D Dw : ℝ}
    {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)

theorem geomX : RegionalAgreement b.X p.ref := by
  have h := realStep_geometry b.X
  rw [b.realX] at h
  exact ⟨h.grid.trans b.data.geometry.grid,h.fine.trans b.data.geometry.fine,
    h.coarse.trans b.data.geometry.coarse,h.scale.trans b.data.geometry.scale⟩

theorem geomY : RegionalAgreement b.Y p.ref := by
  have h := realStep_geometry b.Y
  rw [b.realY] at h
  have hg := b.data.geometry' (p := p)
  exact ⟨h.grid.trans hg.grid,h.fine.trans hg.fine,h.coarse.trans hg.coarse,h.scale.trans hg.scale⟩

theorem angleX : b.X.u' = p.w := by
  have h := b.data.regular.scaleU.2
  rw [← b.realX] at h
  exact h

theorem angleY : b.Y.u' = p.w := by
  have h := b.data.regular'.scaleU.2
  rw [← b.realY] at h
  exact h

theorem regionX : p.region = b.X.selections.support C := by
  have h : b.X.selections.support C = b.Y.selections.support C := by rw [b.common.same]; rfl
  exact b.region.trans h.symm

theorem supportX (l : StepLabel G G') (hl : l ∈ C) : b.X.supp l ⊆ p.region := by
  rw [b.regionX]
  exact Finset.subset_biUnion_of_mem _ hl

theorem supportY (l : StepLabel G G') (hl : l ∈ C) : b.Y.supp l ⊆ p.region := by
  rw [b.region]
  exact Finset.subset_biUnion_of_mem _ hl

theorem goodX (V : Config G' n) (q : Config G n) (hV : b.Y.GoodOutput C V)
    (l : StepLabel G G') (hl : l ∈ C) :
    b.X.IsGood ⟨p.region,p.marks,V,q⟩ (b.X.supp l) := by
  have hVX := (b.common.goodOutput C V).mpr hV
  intro e he hm
  exact hVX l hl e he (by simpa only [← b.marks] using hm)

theorem goodY (V : Config G' n) (q : Config G n) (hV : b.Y.GoodOutput C V)
    (l : StepLabel G G') (hl : l ∈ C) :
    b.Y.IsGood ⟨p.region,p.marks,V,q⟩ (b.Y.supp l) := by
  intro e he hm
  exact hV l hl e he (by simpa only [← b.marks] using hm)

end PairFactors
end SigmaModel.WeightFactor
