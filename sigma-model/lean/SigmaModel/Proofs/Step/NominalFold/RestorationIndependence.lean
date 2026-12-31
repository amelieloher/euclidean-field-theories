module

public import SigmaModel.Defs.Step.Restore

/-! The nominal energy and polynomial families depend only on the step data (L2068–L2090). -/

public section

namespace SigmaModel.Restoration

theorem energyRaw_update_raw {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (F : TermFamily 𝕜 n Lattice) :
    ({R with raw := F}).energyRaw = R.energyRaw := by
  cases R
  rfl

theorem polyRaw_update_raw {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (F : TermFamily 𝕜 n Lattice) (B : 𝕜) :
    ({R with raw := F}).polyRaw B = R.polyRaw B := by
  cases R
  rfl

end SigmaModel.Restoration

namespace SigmaModel.StepData

theorem restoration_energyRaw_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepData)
    {e v : Amb n} (h : IsFrame e v) (D D' : BulkPart 𝕜 n) :
    (X.restoration D h).energyRaw = (X.restoration D' h).energyRaw :=
  (X.restoration D' h).energyRaw_update_raw (X.onPlane D).smoothOut

theorem restoration_polyRaw_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepData)
    {e v : Amb n} (h : IsFrame e v) (D D' : BulkPart 𝕜 n) (B : 𝕜) :
    (X.restoration D h).polyRaw B = (X.restoration D' h).polyRaw B :=
  (X.restoration D' h).polyRaw_update_raw (X.onPlane D).smoothOut B

end SigmaModel.StepData
