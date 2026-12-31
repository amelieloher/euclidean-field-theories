module

public import SigmaModel.Proofs.Step.MaskChangeDisk.Majorants
public import SigmaModel.Proofs.Step.DiskHolomorphic.Scalars

/-! Test data for RestoredMaskChangeDiskSums, L7005–L7033. -/

public section

namespace SigmaModel.MaskChangeDisk

open Classical

local notation "Key" => Finset Lattice × Finset (EdgeOf Lattice)

variable {n : ℕ} {X₀ : StepData} {D : ℂ → BulkPart ℂ n}
variable {e v : Amb n} {h : IsFrame e v} {U : Set ℂ}

/-- The absolute tests, holomorphy and fixed-energy budgets needed at restoration. -/
structure Tests (X₀ : StepData) (D : ℂ → BulkPart ℂ n) (h : IsFrame e v)
    (U : Set ℂ) : Prop where
  value_holo : ∀ Y P E, DifferentiableOn ℂ (fun z =>
    (X₀.restoration (D z) h).testValue ((X₀.restoration (D z) h).raw Y P E)) U
  slope_holo : ∀ Y P E μ, DifferentiableOn ℂ (fun z =>
    (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y P E)) U
  local_bounds : ∀ a ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
    (∀ Y, DiskMajorized (Metric.ball a ε) (fun (p : Key) z =>
      (X₀.restoration (D z) h).testValue ((X₀.restoration (D z) h).raw Y p.1 p.2))) ∧
    (∀ Y μ, DiskMajorized (Metric.ball a ε) (fun (p : Key) z =>
      (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y p.1 p.2)))
  shift_bound : ∀ z ∈ U, ‖(X₀.restoration (D z) h).shift‖ ≤ X₀.b / 4
  energy_slopes : ∀ Y μ, Summable fun p : Key =>
    ‖(X₀.restoration (D 0) h).testSlope μ Y ((X₀.restoration (D 0) h).energyRaw Y p.1 p.2)‖
  energy_changes : ∀ Y V, Summable fun P => ‖(X₀.restoration (D 0) h).energyChange Y P V‖

theorem Tests.shift_holo (ht : Tests X₀ D h U) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U := by
  apply DiskHolomorphic.shift_holo h ht.slope_holo
  intro a ha
  obtain ⟨ε, hε, hsub, _, hm⟩ := ht.local_bounds a ha
  exact ⟨ε, hε, hsub, hm 0 0⟩


end SigmaModel.MaskChangeDisk
