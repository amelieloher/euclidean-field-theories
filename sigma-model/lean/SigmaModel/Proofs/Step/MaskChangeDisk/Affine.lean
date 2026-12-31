module

public import SigmaModel.Proofs.Step.MaskChangeDisk.TestData
public import SigmaModel.Proofs.Step.MaskChangeDisk.FixedData

/-! The affine graph contributions of RestoredMaskChangeDiskSums, L7023–L7033. -/

public section

namespace SigmaModel.MaskChangeDisk

open Classical

local notation "Key" => Finset Lattice × Finset (EdgeOf Lattice)

variable {n : ℕ} {X₀ : StepData} {D : ℂ → BulkPart ℂ n}
variable {e v : Amb n} {h : IsFrame e v} {U : Set ℂ}

@[expose] noncomputable def affinePart (R : Restoration ℂ n) (Y : Lattice)
    (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) : ℂ :=
  R.testValue (R.raw Y P E) * (1 - Periods.plane.short R.u E V) +
    ∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : ℂ) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)

theorem affine_majorized (ht : Tests X₀ D h U) {B : Set ℂ} (hsub : B ⊆ U)
    (Y : Lattice) (V : Config Lattice n)
    (hv : DiskMajorized B (fun (p : Key) z =>
      (X₀.restoration (D z) h).testValue ((X₀.restoration (D z) h).raw Y p.1 p.2)))
    (hs : ∀ μ, DiskMajorized B (fun (p : Key) z =>
      (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y p.1 p.2))) :
    DiskMajorized B (fun (p : Key) z =>
      affinePart (X₀.restoration (D z) h) Y p.1 p.2 V) := by
  let R := fun z => X₀.restoration (D z) h
  let c (p : Key) : ℂ := 1 - Periods.plane.short X₀.u' p.2 V
  let d (p : Key) : ℂ :=
    Periods.plane.short X₀.u' ((R 0).star Y) V - Periods.plane.short X₀.u' p.2 V
  have hc (p : Key) : ‖c p‖ ≤ 1 := by
    unfold c Periods.short
    split_ifs <;> simp
  have hd (p : Key) : ‖d p‖ ≤ 1 := by
    unfold d Periods.short
    split_ifs <;> simp
  have hval := hv.mul_bounded (g := fun p _ => c p) (C := 1) (fun p _ _ => hc p)
  have hsl (μ : Fin 2) : DiskMajorized B (fun (p : Key) z =>
      (R z).slopeRest μ Y p.1 p.2) := by
    let f (p : Key) := (R 0).testSlope μ Y ((R 0).energyRaw Y p.1 p.2)
    have hf : DiskMajorized B (fun p _ => f p) :=
      DiskMajorized.const (ht.energy_slopes Y μ)
    have hm := hf.mul_bounded (g := fun _ z => (R z).shift) (C := X₀.b / 4)
      (fun _ z hz => ht.shift_bound z (hsub hz))
    have hm' : DiskMajorized B (fun p z => (R z).shift * f p) := by
      simpa only [mul_comm] using hm
    have heq : (fun (p : Key) z => (R z).slopeRest μ Y p.1 p.2) =
        (fun p z => (R z).testSlope μ Y ((R z).raw Y p.1 p.2) - (R z).shift * f p) := by
      funext p z
      exact slopeRest_eq X₀ h (D z) (D 0) μ Y p.1 p.2
    rw [heq]
    exact (hs μ).sub hm'
  let F (μ : Fin 2) (p : Key) (z : ℂ) :=
    (R z).slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : ℂ) * d p
  have hterm (μ : Fin 2) : DiskMajorized B (F μ) := ((hsl μ).mul_bounded
    (g := fun _ _ => (axisSquare μ Y V : ℂ)) (C := ‖(axisSquare μ Y V : ℂ)‖)
    (fun _ _ _ => le_rfl)).mul_bounded (g := fun p _ => d p) (C := 1)
    (fun p _ _ => hd p)
  have hstar (z : ℂ) : (R z).star Y = (R 0).star Y := star_eq X₀ h (D z) (D 0) Y
  change DiskMajorized B (fun (p : Key) z => affinePart (R z) Y p.1 p.2 V)
  simp only [affinePart, hstar]
  exact hval.add_family (DiskMajorized.finset_sum Finset.univ F (fun μ _ => hterm μ))

theorem affine_holo (ht : Tests X₀ D h U) (Y : Lattice) (p : Key)
    (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z =>
      affinePart (X₀.restoration (D z) h) Y p.1 p.2 V) U := by
  let R := fun z => X₀.restoration (D z) h
  have hs := ht.shift_holo
  have hsl (μ : Fin 2) :
      DifferentiableOn ℂ (fun z => (R z).slopeRest μ Y p.1 p.2) U := by
    have heq : (fun z => (R z).slopeRest μ Y p.1 p.2) =
        (fun z => (R z).testSlope μ Y ((R z).raw Y p.1 p.2) -
          (R z).shift * (R 0).testSlope μ Y ((R 0).energyRaw Y p.1 p.2)) := by
      funext z
      exact slopeRest_eq X₀ h (D z) (D 0) μ Y p.1 p.2
    rw [heq]
    exact (ht.slope_holo Y p.1 p.2 μ).sub (hs.mul
      (differentiableOn_const (c := (R 0).testSlope μ Y ((R 0).energyRaw Y p.1 p.2))))
  let c : ℂ := 1 - Periods.plane.short X₀.u' p.2 V
  let d : ℂ := Periods.plane.short X₀.u' ((R 0).star Y) V -
    Periods.plane.short X₀.u' p.2 V
  have hv := (ht.value_holo Y p.1 p.2).mul (differentiableOn_const (c := c))
  have hf (μ : Fin 2) := ((hsl μ).mul
    (differentiableOn_const (c := (axisSquare μ Y V : ℂ)))).mul
    (differentiableOn_const (c := d))
  have hf' : DifferentiableOn ℂ (fun z => ∑ μ : Fin 2,
      (R z).slopeRest μ Y p.1 p.2 * (axisSquare μ Y V : ℂ) * d) U :=
    DifferentiableOn.fun_sum fun μ _ => hf μ
  have hstar (z : ℂ) : (R z).star Y = (R 0).star Y := star_eq X₀ h (D z) (D 0) Y
  change DifferentiableOn ℂ (fun z => affinePart (R z) Y p.1 p.2 V) U
  simp only [affinePart, hstar]
  exact hv.add hf'


end SigmaModel.MaskChangeDisk
