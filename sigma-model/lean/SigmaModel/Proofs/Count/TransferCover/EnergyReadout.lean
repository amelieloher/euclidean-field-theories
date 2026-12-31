module

public import SigmaModel.Proofs.Count.TransferCover.StepFrames

/-! The energy list is independent of the input bulk family (L7023–L7027). -/

public section

namespace SigmaModel.CountTransferCover

private theorem energyRaw_congr {n : ℕ} (R S : Restoration ℂ n)
    (hg : R.geom = S.geom) (hl : R.lvl = S.lvl) (hs : R.sym = S.sym) :
    R.energyRaw = S.energyRaw := by
  funext Y P E V
  unfold Restoration.energyRaw
  simp only [Restoration.squareGraph, Restoration.graph, Restoration.squareAvg,
    Restoration.squarePart, Restoration.rootPart, hg, hl, hs]
  rfl

private theorem step_energy_eq {n : ℕ} (X : StepData) (D D' : BulkPart ℂ n)
    {e v : Amb n} (h : IsFrame e v) :
    (X.restoration D h).energyRaw = (X.restoration D' h).energyRaw :=
  energyRaw_congr _ _ rfl rfl rfl

/-- The energy data are independent of the raw input family. -/
theorem energy_conclusion_actual {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepData) (D : BulkPart ℂ n) (Z : StepOn ℂ n G G') (K : ℝ)
    (hE : energyConclusion 0 K X D Z) {e v : Amb n} (h : IsFrame e v) :
    EnergyRows h (X.restoration D h).energyRaw X.u' K := by
  rw [← step_energy_eq X (⟨0, 0, 0⟩ : BulkPart ℂ n) D h]
  exact hE e v h

end SigmaModel.CountTransferCover





