module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Tools.Place.Place

/-! Clipped evaluation fields for ModelTaylor (L2066, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- A field agreeing with the output in its read ball and taking the pole elsewhere. -/
@[expose] noncomputable def clipped {n : ℕ} (X : StepData) (Y : Lattice)
    (V : Config Lattice n) : Config Lattice n :=
  fun x => if x ∈ Periods.plane.ball X.M' Y then V x else V Y

theorem clipped_anchor {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n) :
    clipped X Y V Y = V Y := by
  simp [clipped]

theorem clipped_eq {n : ℕ} {X : StepData} {Y x : Lattice} (V : Config Lattice n)
    (hx : x ∈ Periods.plane.ball X.M' Y) : clipped X Y V x = V x := by
  simp [clipped, hx]

/-- Tangential legs are exactly the scaled tangent field of the clipped configuration. -/
theorem clipped_leg {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    (x : Lattice) :
    X.legs Y V 0 (.out x) =
      X.eps⁻¹ • tang (clipped X Y V Y : Amb n) (clipped X Y V x : Amb n) := by
  rw [clipped_anchor]
  by_cases hx : x ∈ Periods.plane.ball X.M' Y
  · simp [StepData.legs, legValue, clipped, hx]
  · simp [StepData.legs, legValue, clipped, tang, hx]

end SigmaModel.ModelTaylorAux

