module

public import SigmaModel.Defs.Step.Restore

/-! Independence of energy and polynomial coefficients from the input errors (L7005–L7019). -/

public section

namespace SigmaModel.DiskHolomorphic

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem energyRaw_update (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice) :
    ({R with raw := F} : Restoration 𝕜 n).energyRaw = R.energyRaw := by
  cases R
  rfl

private theorem testSlope_update (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice)
    (μ : Fin 2) (Y : Lattice) (f : Config Lattice n → 𝕜) :
    ({R with raw := F} : Restoration 𝕜 n).testSlope μ Y f = R.testSlope μ Y f := by
  cases R
  rfl

private theorem polyRaw_update (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice) (B : 𝕜) :
    ({R with raw := F} : Restoration 𝕜 n).polyRaw B = R.polyRaw B := by
  cases R
  rfl

variable (X : StepData) (D D' : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v)

private theorem restore_update :
    X.restoration D h =
      {X.restoration D' h with raw := (X.onPlane D).smoothOut} := by
  rfl

theorem energyRaw_eq_inputs :
    (X.restoration D h).energyRaw = (X.restoration D' h).energyRaw := by
  exact (congrArg Restoration.energyRaw (restore_update X D D' h)).trans
    (energyRaw_update _ _)

theorem energySlope_eq_inputs (μ : Fin 2) (Y : Lattice)
    (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    (X.restoration D h).testSlope μ Y ((X.restoration D h).energyRaw Y P E) =
      (X.restoration D' h).testSlope μ Y ((X.restoration D' h).energyRaw Y P E) := by
  let R := X.restoration D h
  let R' := X.restoration D' h
  let f := R'.energyRaw Y P E
  have hE := congrArg (fun F : TermFamily 𝕜 n Lattice => R.testSlope μ Y (F Y P E))
    (energyRaw_eq_inputs X D D' h)
  have hS := congrArg (fun S : Restoration 𝕜 n => S.testSlope μ Y f)
    (restore_update X D D' h)
  exact hE.trans (hS.trans (testSlope_update R' (X.onPlane D).smoothOut μ Y f))

theorem polyRaw_eq_inputs (B : 𝕜) :
    (X.restoration D h).polyRaw B = (X.restoration D' h).polyRaw B := by
  exact (congrArg (fun R : Restoration 𝕜 n => R.polyRaw B) (restore_update X D D' h)).trans
    (polyRaw_update _ _ _)

end SigmaModel.DiskHolomorphic

