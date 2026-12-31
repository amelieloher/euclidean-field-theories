module

public import SigmaModel.Defs.JoinCont.Path
public import SigmaModel.Defs.Join.Cutoff
public import SigmaModel.Defs.Join.Variation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # C1–C2, P2:L4158–4219
Logarithmic polar coordinates and the potential for the compensated variations.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

def joinContAnnulus (a b : ℝ) : Set E2 := {x | a < ‖x‖ ∧ ‖x‖ < b}

def joinPolar (ρ θ : ℝ) : E2 :=
  Real.exp ρ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

def joinAngularDeriv (v : JoinContField) (ρ θ : ℝ) : Amb 3 :=
  deriv (fun t => v (joinPolar ρ t)) θ

def joinRadialDeriv (v : JoinContField) (ρ θ : ℝ) : Amb 3 :=
  deriv (fun t => v (joinPolar t θ)) ρ

def joinTraceEnergy (v : JoinContField) (ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖joinAngularDeriv v ρ θ‖ ^ 2

def joinTraceDefect (v : JoinContField) (c : Sph 3) (ρ η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + η) +
      Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + η)

def joinContBand (ρ s : ℝ) : Set E2 :=
  joinContAnnulus (Real.exp (ρ - 4 * s)) (Real.exp (ρ + 4 * s))

/-- Cutoff is smooth on the plane, with compact support in the open annulus. -/
def JoinContCutoff (a r b : ℝ) (χ : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ joinContAnnulus a b ∧
  (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x, r ≤ ‖x‖ → ‖x‖ ≤ Real.exp 1 * r → χ x = 1)

/-- Read the actual lattice variation at unit values only. The extension fixes
all nonunit values, which can occur outside the buffered disk. -/
def joinContStep (v : JoinContField) (c : Sph 3) (χ : E2 → ℝ)
    (a : Fin 3) (τ : ℝ) (x : E2) : Amb 3 :=
  if h : ‖v x‖ = 1 then
    joinCurve c ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩ a (χ x) τ
  else v x

def joinContPotential (R α ν A ρ s B η : ℝ) (c : Sph 3)
    (χ : E2 → ℝ) (v q : JoinContField) (T : ℝ) : ℝ :=
  (joinContEnergy q (joinContDisk R) - joinContEnergy v (joinContDisk R) + ν) / α +
  (∫ x in joinContDisk R,
    (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T *
      Real.sqrt (joinDefect c (q x) + η)) +
  A * Real.exp (-T) * joinTraceDefect q c ρ η +
  (joinTraceEnergy q ρ / (16 * B) + joinContEnergy q (joinContBand ρ s) /
    (64 * s * B)) / 16

/-- Constant on a neighbourhood of a positive radius circle. -/
def JoinContCollar (v : JoinContField) (r : ℝ) (c : Sph 3) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d < r ∧ ∀ x, |‖x‖ - r| < d → v x = (c : Amb 3)

end
end SigmaModel

