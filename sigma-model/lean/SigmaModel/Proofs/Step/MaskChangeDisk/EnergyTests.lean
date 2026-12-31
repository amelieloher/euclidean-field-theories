module

public import SigmaModel.Proofs.Step.MaskChangeDisk.UniformInputs
public import SigmaModel.Proofs.Step.MaskChangeDisk.FixedData

/-! Fixed-energy tests for RestoredMaskChangeDiskSums, L7010–L7027. -/

public section

namespace SigmaModel.MaskChangeDisk

variable {n : ℕ} {X₀ : StepData} {e v : Amb n}

theorem energy_slopes_fixed (hEnergy : EnergySlopesAt n X₀) (D : BulkPart ℂ n)
    (h : IsFrame e v) (Y : Lattice) (μ : Fin 2) :
    Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖(X₀.restoration D h).testSlope μ Y ((X₀.restoration D h).energyRaw Y p.1 p.2)‖ := by
  let Z : BulkPart ℂ n := ⟨0, 0, 0⟩
  let R := X₀.restoration D h
  let S := X₀.restoration Z h
  have hE : R.energyRaw = S.energyRaw := energyRaw_eq X₀ h D Z
  have hs (f : Config Lattice n → ℂ) : R.testSlope μ Y f = S.testSlope μ Y f :=
    testSlope_eq X₀ h D Z μ Y f
  change Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
    ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖
  simp only [hE, hs]
  exact hEnergy e v h Y μ

theorem energy_changes_fixed {Cl : StepClass} (hCl : Cl.IsValid)
    (hGeom : GeometryAt Cl X₀) (D : BulkPart ℂ n) (h : IsFrame e v)
    (Y : Lattice) (V : Config Lattice n) :
    Summable fun P => ‖(X₀.restoration D h).energyChange Y P V‖ := by
  let R := X₀.restoration D h
  have hrows (e : EdgeOf Lattice) :
      Summable (fun f : EdgeOf Lattice =>
        ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ∧
      (∑' f : EdgeOf Lattice,
        ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ Cl.B := by
    change Summable (fun f : EdgeOf Lattice =>
      ‖X₀.S.edge (X₀.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ∧
      (∑' f : EdgeOf Lattice,
        ‖X₀.S.edge (X₀.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ Cl.B
    exact hGeom.2 e
  exact R.energyChange_summable Y V Cl.B hCl.B_pos.le
    (fun e => (hrows e).1) (fun e => (hrows e).2)

end SigmaModel.MaskChangeDisk

