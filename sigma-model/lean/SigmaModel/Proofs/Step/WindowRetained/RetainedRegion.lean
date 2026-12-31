module

public import SigmaModel.Proofs.Step.WindowRetained.UniformRetainedData
public import SigmaModel.Proofs.Step.WindowRetained.PaddedRegion
public import SigmaModel.Proofs.Step.WindowRetained.RealCumulants
public import SigmaModel.Proofs.Step.WindowRetained.CastSmooth
public import SigmaModel.Proofs.Step.WindowRetained.RetainedLabels

/-! The finite common region and its real-valued gathered cumulant identity,
LowWindowRetainedBound, L2012–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory Bg.Polymer

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "B" => paddedRegion (X) Y
local notation "E" => Periods.plane.bondsIn P

/-- The finite retained labels in the prescribed gather ball. -/
structure RetainedLabelList where
  labels : Finset (StepLabel Lattice Lattice)
  complete : ∀ a, a ∈ labels ↔ a.order < 6 ∧ (X).supp a ⊆ P

theorem retained_label_list :
    Nonempty (RetainedLabelList (n := n) X₀ Y) := by
  have h := retained_labels_finite (X) P
  exact ⟨⟨h.toFinset,fun a => Set.Finite.mem_toFinset h⟩⟩

end SigmaModel.WindowRetained
