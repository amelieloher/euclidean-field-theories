module

public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.WindowRetained.NoisyEval
public import SigmaModel.Proofs.Step.WindowRetained.OutputRead

/-! The finite noisy coefficient sum reads precisely the common external ball,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

theorem window_value_depends {n : ℕ} (X₀ : StepData) (Y o : Lattice) (B : Finset Lattice)
    (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
    (L : Finset (Leg Lattice Lattice)) (N : ℕ) :
    DependsOn (windowFormalValue Y B Z o L N) (Periods.plane.ball X₀.M' Y : Set Lattice) := by
  intro V W h
  unfold windowFormalValue
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact noisy_depends X₀ Y ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z)
    (((X₀.shortIn n).term j o).inWindow L) h

theorem window_value_extension {n : ℕ} (X₀ : StepData) (Y o : Lattice) (B : Finset Lattice)
    (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
    (L : Finset (Leg Lattice Lattice)) (N : ℕ) (V : Config Lattice n) :
    windowFormalValue Y B Z o L N (constantExtension (Periods.plane.ball X₀.M' Y) Y V) =
      windowFormalValue Y B Z o L N V :=
  window_value_depends X₀ Y o B Z L N (constantExtension_agree _ Y V)

end SigmaModel.WindowRetained.CommonRead
