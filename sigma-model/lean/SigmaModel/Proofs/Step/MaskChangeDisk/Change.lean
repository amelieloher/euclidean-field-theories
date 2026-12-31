module

public import SigmaModel.Proofs.Step.MaskChangeDisk.Affine

/-! The grouped mask changes of RestoredMaskChangeDiskSums, L7023–L7033. -/

public section

namespace SigmaModel.MaskChangeDisk

open Classical

local notation "Key" => Finset Lattice × Finset (EdgeOf Lattice)

variable {n : ℕ} {X₀ : StepData} {D : ℂ → BulkPart ℂ n}
variable {e v : Amb n} {h : IsFrame e v} {U : Set ℂ}

/-- For the entire list at an anchor, the mask changes have a common absolute
majorant on a neighborhood of each disk point. -/
theorem Tests.rest_majorized (ht : Tests X₀ D h U) (a : ℂ) (ha : a ∈ U)
    (Y : Lattice) (V : Config Lattice n) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DiskMajorized (Metric.ball a ε) (fun P z => (X₀.restoration (D z) h).restChange Y P V) := by
  obtain ⟨ε, hε, hsub, hv, hs⟩ := ht.local_bounds a ha
  have hf := affine_majorized ht hsub Y V (hv Y) (hs Y)
  have hg := hf.tsum_prod_right ⟨a, Metric.mem_ball_self hε⟩
  let R := fun z => X₀.restoration (D z) h
  have he : DiskMajorized (Metric.ball a ε) (fun P _ => (R 0).energyChange Y P V) :=
    DiskMajorized.const (ht.energy_changes Y V)
  have hm := he.mul_bounded (g := fun _ z => (R z).shift) (C := X₀.b / 4)
    (fun _ z hz => ht.shift_bound z (hsub hz))
  have hm' : DiskMajorized (Metric.ball a ε) (fun P z => (R z).shift *
      (R z).energyChange Y P V) := by
    have heq (z : ℂ) (P : Finset Lattice) :
        (R z).energyChange Y P V = (R 0).energyChange Y P V :=
      energyChange_eq X₀ h (D z) (D 0) Y P V
    simp only [heq]
    simpa only [mul_comm] using hm
  exact ⟨ε, hε, hsub, hg.add_family hm'⟩

/-- Each mask-change function is holomorphic, including its internal
infinite graph sum. -/
theorem Tests.rest_holo (ht : Tests X₀ D h U) (Y : Lattice) (P : Finset Lattice)
    (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).restChange Y P V) U := by
  let R := fun z => X₀.restoration (D z) h
  have hf : DifferentiableOn ℂ (fun z => ∑' E, affinePart (R z) Y P E V) U := by
    apply DiskMajorized.differentiableOn_tsum
    · intro E
      exact affine_holo ht Y (P, E) V
    · intro a ha
      obtain ⟨ε, hε, hsub, hv, hs⟩ := ht.local_bounds a ha
      exact ⟨ε, hε, hsub, (affine_majorized ht hsub Y V (hv Y) (hs Y)).prod_factor P⟩
  have hg : DifferentiableOn ℂ (fun z => (R z).shift * (R z).energyChange Y P V) U := by
    have heq (z : ℂ) : (R z).energyChange Y P V = (R 0).energyChange Y P V :=
      energyChange_eq X₀ h (D z) (D 0) Y P V
    simp only [heq]
    exact ht.shift_holo.mul (differentiableOn_const (c := (R 0).energyChange Y P V))
  exact hf.add hg

end SigmaModel.MaskChangeDisk


