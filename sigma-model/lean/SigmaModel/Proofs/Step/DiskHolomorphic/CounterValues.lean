module

public import SigmaModel.Proofs.Step.DiskHolomorphic.Scalars
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import SigmaModel.Proofs.Step.DiskHolomorphic.FixedGeometry

/-! Holomorphic counterterm values, L7005–L7019 and L7030. -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical

variable {n : ℕ} {U : Set ℂ} {X₀ : StepData} {D : ℂ → BulkPart ℂ n}
variable {e v : Amb n} (h : IsFrame e v)

theorem strength_holo
    (hs : DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).strength) U := by
  change DifferentiableOn ℂ (fun z => (X₀.b : ℂ) + (X₀.restoration (D z) h).shift) U
  exact (differentiableOn_const (X₀.b : ℂ)).add hs

private theorem poly_holo (R : Restoration ℂ n) (B : ℂ → ℂ)
    (hB : DifferentiableOn ℂ B U) (hb : ∀ z ∈ U, B z ≠ 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z => R.polyRaw (B z) Y P E V) U := by
  unfold Restoration.polyRaw
  apply DifferentiableOn.fun_sum
  intro p _
  exact (hB.zpow (m := (p.2 : ℤ) - p.1) (Or.inl hb)).mul (differentiableOn_const _)

private theorem slope_holo
    (ha : ∀ Y P E μ, DifferentiableOn ℂ (fun z =>
      (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y P E)) U)
    (hs : DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (μ : Fin 2) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).slopeRest μ Y P E) U := by
  let R₀ := X₀.restoration (D 0) h
  refine ((ha Y P E μ).sub
    (hs.mul (differentiableOn_const (R₀.testSlope μ Y (R₀.energyRaw Y P E))))).congr ?_
  intro z hz
  simp only [Restoration.slopeRest, energySlope_eq_inputs X₀ (D z) (D 0) h, R₀,
    Pi.sub_apply, Pi.mul_apply]

private theorem energy_holo
    (hs : DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift *
      (X₀.restoration (D z) h).energyRaw Y P E V) U := by
  refine (hs.mul (differentiableOn_const
    ((X₀.restoration (D 0) h).energyRaw Y P E V))).congr ?_
  intro z hz
  simp only [energyRaw_eq_inputs X₀ (D z) (D 0) h, Pi.mul_apply]

private theorem poly_line
    (hs : DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U)
    (hb : ∀ z ∈ U, (X₀.restoration (D z) h).strength ≠ 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).polyRaw
      (X₀.restoration (D z) h).strength Y P E V) U := by
  refine (poly_holo (X₀.restoration (D 0) h) (fun z => (X₀.restoration (D z) h).strength)
    (strength_holo (X₀ := X₀) (D := D) h hs) hb Y P E V).congr ?_
  intro z hz
  rw [polyRaw_eq_inputs X₀ (D z) (D 0) h]

theorem counter_holo
    (hv : ∀ Y P E V, DifferentiableOn ℂ
      (fun z => (X₀.onPlane (D z)).smoothOut Y P E V) U)
    (ha : ∀ Y P E μ, DifferentiableOn ℂ (fun z =>
      (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y P E)) U)
    (hs : DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U)
    (hb : ∀ z ∈ U, (X₀.restoration (D z) h).strength ≠ 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).counter Y P E V) U := by
  let R := fun z => X₀.restoration (D z) h
  have hval : DifferentiableOn ℂ (fun z => (R z).testValue ((R z).raw Y P E)) U := by
    simpa only [Restoration.testValue, StepData.restoration, R] using hv Y P E (fun _ => tilt h 0)
  have haxes : DifferentiableOn ℂ (fun z => ∑ μ : Fin 2,
      (R z).slopeRest μ Y P E * (axisSquare μ Y V : ℂ)) U :=
    DifferentiableOn.fun_sum fun μ _ => (slope_holo (X₀ := X₀) (D := D) h ha hs Y P E μ).mul
      (differentiableOn_const (axisSquare μ Y V : ℂ))
  refine (((hval.add haxes).add (energy_holo (X₀ := X₀) (D := D) h hs Y P E V)).add
      (poly_line (X₀ := X₀) (D := D) h hs hb Y P E V)).congr ?_
  intro z hz
  simp only [Restoration.counter, Pi.add_apply, R]
  rfl

end SigmaModel.DiskHolomorphic


