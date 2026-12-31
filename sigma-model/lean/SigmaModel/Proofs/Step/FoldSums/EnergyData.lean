module

public import SigmaModel.Defs.Step.Restore

/-! Independence of the energy affine tests from the raw errors (L2116–L2126). -/

public section

namespace SigmaModel.Restoration

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- Changing only the raw errors leaves the energy family unchanged. -/
theorem energyRaw_updateRaw (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice) :
    ({R with raw := F} : Restoration 𝕜 n).energyRaw = R.energyRaw := by
  rfl

/-- The affine test of the energy family is independent of the raw errors. -/
theorem energySlope_updateRaw (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice)
    (μ : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ({R with raw := F} : Restoration 𝕜 n).testSlope μ Y
      (({R with raw := F} : Restoration 𝕜 n).energyRaw Y P E) =
        R.testSlope μ Y (R.energyRaw Y P E) := by
  rw [energyRaw_updateRaw]
  rfl

end SigmaModel.Restoration
