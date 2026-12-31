module

public import SigmaModel.Proofs.Step.WindowRetained.OriginGrouping
public import SigmaModel.Proofs.Step.LowExpansion.FormalValue

/-! The physical and formal sums with a common pole at Y and an arbitrary origin,
LowWindowRetainedBound, L2036–L2048. -/

@[expose] public section

namespace SigmaModel.WindowRetained.CommonRead

open LowExpansionAux

variable {n : ℕ} {X₀ : StepData} (Y : Lattice) (B : Finset Lattice)
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (o : Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)

noncomputable def commonFactor (j : Fin 2) (V : Config Lattice n) : ℝ :=
  restrictedExpo (X) ((X).calmState B V Z) j (Periods.plane.ball X₀.M' Y) o

noncomputable def commonCutValue (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range 8, X₀.eps^((j:ℤ)-2) *
    (PowerSeries.coeff j ((Icut).exponentAt o)).eval (readLegs X₀ Y V (B := B) Z)

noncomputable def commonFormalValue (N : ℕ) (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range N, X₀.eps^((j:ℤ)-2) *
    (PowerSeries.coeff j ((X₀.shortIn n).exponentAt o)).eval (readLegs X₀ Y V (B := B) Z)

noncomputable def windowFormalValue (J : Finset (Leg Lattice Lattice))
    (N : ℕ) (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range N, X₀.eps^j *
    (((X₀.shortIn n).term j o).inWindow J).eval (readLegs X₀ Y V (B := B) Z)

end SigmaModel.WindowRetained.CommonRead
