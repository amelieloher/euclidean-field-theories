module

public import SigmaModel.Defs.Step.Restore

/-! The parameter-independent mask and energy data, L7010–L7027. -/

public section

namespace SigmaModel.MaskChangeDisk

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X₀ : StepData)
variable {e v : Amb n} (h : IsFrame e v) (D D' : BulkPart 𝕜 n)

theorem energyRaw_eq :
    (X₀.restoration D h).energyRaw = (X₀.restoration D' h).energyRaw := by
  funext Y P E V
  simp only [Restoration.energyRaw]
  apply congrArg (fun z : ℝ => (z : 𝕜))
  apply tsum_congr
  intro l
  apply if_congr
  · simp only [Restoration.squareGraph, Restoration.graph, StepData.restoration]
  · simp only [Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart,
      StepData.restoration]
  · rfl

theorem testSlope_eq (μ : Fin 2) (Y : Lattice) (f : Config Lattice n → 𝕜) :
    (X₀.restoration D h).testSlope μ Y f = (X₀.restoration D' h).testSlope μ Y f := by
  simp only [Restoration.testSlope, StepData.restoration]

theorem star_eq (Y : Lattice) :
    (X₀.restoration D h).star Y = (X₀.restoration D' h).star Y := by
  simp only [Restoration.star, Restoration.graph, StepData.restoration]

theorem slopeRest_eq (μ : Fin 2) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) :
    (X₀.restoration D h).slopeRest μ Y P E =
      (X₀.restoration D h).testSlope μ Y ((X₀.restoration D h).raw Y P E) -
      (X₀.restoration D h).shift *
        (X₀.restoration D' h).testSlope μ Y ((X₀.restoration D' h).energyRaw Y P E) := by
  unfold Restoration.slopeRest
  rw [energyRaw_eq X₀ h D D', testSlope_eq X₀ h D D' μ Y
    ((X₀.restoration D' h).energyRaw Y P E)]

theorem energyChange_eq (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    (X₀.restoration D h).energyChange Y P V =
      (X₀.restoration D' h).energyChange Y P V := by
  unfold Restoration.energyChange
  apply congrArg (fun z : ℝ => (z : 𝕜))
  apply congrArg₂ (fun x y : ℝ => x + y)
  · apply if_congr
    · rfl
    · simp only [Restoration.star, Restoration.graph, StepData.restoration]
    · rfl
  · apply tsum_congr
    intro l
    apply if_congr
    · simp only [Restoration.squareGraph, Restoration.graph, StepData.restoration]
    · simp only [Restoration.squareGraph, Restoration.graph, Restoration.rootPart,
        StepData.restoration]
    · rfl

end SigmaModel.MaskChangeDisk
