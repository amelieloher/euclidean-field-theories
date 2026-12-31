module

public import SigmaModel.Proofs.Step.LowExpansion.EndpointOut
public import SigmaModel.Proofs.Step.LowExpansion.CutFormal

/-! The two finite-region factors and evaluated formal series (L2038–L2060). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

variable {n : ℕ} {X₀ : StepData}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)
variable (Y : Lattice) (B : Finset Lattice)
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

noncomputable def formalValueAt (N : ℕ) (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range N, X₀.eps^((j:ℤ)-2) *
    (PowerSeries.coeff j ((I).exponentAt Y)).eval (readLegs X₀ Y V (B := B) Z)

noncomputable def cutFormalValue (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range 8, X₀.eps^((j:ℤ)-2) *
    (PowerSeries.coeff ((j:ℕ)) ((Icut).exponentAt Y)).eval (readLegs X₀ Y V (B := B) Z)

noncomputable def windowFactor (j : Fin 2) (V : Config Lattice n) : ℝ :=
  (X).lowExpo ((X).calmState B V Z) j Y

end SigmaModel.LowExpansionAux
