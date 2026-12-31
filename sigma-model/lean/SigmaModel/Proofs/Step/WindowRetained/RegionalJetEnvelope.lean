module

public import SigmaModel.Proofs.Step.WindowRetained.OriginPhysicalTail
public import SigmaModel.Proofs.Step.WindowRetained.WindowValueTail
public import SigmaModel.Proofs.Step.WindowRetained.UniformTailScale
public import SigmaModel.Proofs.Step.WindowRetained.ReadGeometry
public import SigmaModel.Proofs.Step.WindowRetained.WeightedCoefficients
public import SigmaModel.Proofs.Step.WindowRetained.PhysicalIntegrability
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! One polynomial majorant for all physical and formal integrands on the
whole Gaussian space, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LowExpansionAux CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion (X) Y
local notation "E" => Periods.plane.bondsIn P
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)

structure RegionalJetEnvelope (Z : Ω) (T : ℝ) : Prop where
  label : ∀ a ∈ L, a.order = 2 →
    Periods.plane.SmoothLe 8 X₀.u' Y E (labelValue X B P Y a · Z) (T^600000*labelCharge X a)
  first : ∀ o j, Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o j · Z) (T^600000)
  repeated : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (originRepeat X B P Y L o · Z) (T^600000)
  formal : ∀ o j, j ≤ 6 → Periods.plane.SmoothLe 8 X₀.u' Y E
    (fun V => windowFormalValue Y B Z o J j V) (T^600000)
  coefficient : ∀ o j, j ≤ 5 → Periods.plane.SmoothLe 8 X₀.u' Y E
    (weightedCoefficient X₀ Y B W o j · Z) (T^600000)

end SigmaModel.WindowRetained

