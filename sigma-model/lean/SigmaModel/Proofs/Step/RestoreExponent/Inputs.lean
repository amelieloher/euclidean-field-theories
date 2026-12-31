module

public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Proofs.Step.RestoreExponent.Tests
public import SigmaModel.Proofs.Step.NominalFold.RestorationIndependence

/-! The energy-test inputs for RestoreExponent (L2070, L2097, L2116–L2120). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical

private theorem energyRaw_independent {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v) :
    (X.restoration D h).energyRaw =
      (X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) h).energyRaw :=
  X.restoration_energyRaw_eq h D _

private theorem energySlope_independent {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v)
    (Y : Lattice) (μ : Fin 2) (p : Key) :
    (X.restoration D h).testSlope μ Y ((X.restoration D h).energyRaw Y p.1 p.2) =
      (X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) h).testSlope μ Y
        ((X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) h).energyRaw Y p.1 p.2) := by
  rw [energyRaw_independent X D h]
  simp only [Restoration.testSlope, StepData.restoration]

theorem energy_tests (hEnergy : EnergyTerms.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {_𝕜} _ {_ _} _ _ _ _ _ _ _ _ X₀ D _ =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        R.energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
          ∀ Y μ, HasSum (fun p : Key => R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1 := by
  obtain ⟨_, _, hU⟩ := hEnergy n Cl 0 hn hCl le_rfl
  refine Uniformly.mono (by omega) hU ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  have hE := h 𝕜 e v hf
  refine ⟨?_, ?_⟩
  · rw [energyRaw_independent X₀ D hf]
    exact hE.1
  · intro Y μ
    simp only [energySlope_independent X₀ D hf Y μ]
    exact (hE.2.2 μ Y).1

end SigmaModel.RestoreExponentProof


