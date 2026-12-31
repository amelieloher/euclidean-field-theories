module

public import SigmaModel.Defs.JoinCont.Annulus
public import SigmaModel.Statements.Join.Variation
public import SigmaModel.Statements.Join.Walk

/-! # A5, B and C2, P2:L4162–4171
Spatial first derivatives of the normalized variations and their symmetric Taylor
estimates. The positive regularizer is fixed before the step size.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- A and B, replacing P2:L4162–4171. Joint regularity and speed of a compensated step.
The raw vector stays nonzero at all times on the unit sphere. -/
def JoinContStepRegular.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (v : JoinContField), JoinContRegular R v →
    ∀ (c : Sph 3) (χ : E2 → ℝ), ContDiff ℝ 2 χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2)
        (Set.univ ×ˢ joinContRegion R) ∧
      (∀ τ, JoinContRegular R (joinContStep v c χ a τ)) ∧ joinContStep v c χ a 0 = v ∧
      (∀ τ x, χ x = 0 → joinContStep v c χ a τ x = v x) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ joinContRegion R,
        ‖joinContStep v c χ a s x - joinContStep v c χ a t x‖ ≤ C * |s - t|

/-- A5 at an arbitrary spatial direction. -/
def JoinContVariation.Stmt : Prop :=
  ∀ R : ℝ, ∀ v : JoinContField, JoinContRegular R v →
    ∀ (c : Sph 3) (χ : E2 → ℝ), ContDiff ℝ 2 χ →
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (x : E2), x ∈ joinContRegion R → ∀ d : E2,
      let σ := joinDefect c (v x)
      let κ := fderiv ℝ χ x d
      let P := ‖fderiv ℝ v x d‖ ^ 2
      let f := fun a τ => ‖fderiv ℝ (joinContStep v c χ a τ) x d‖ ^ 2
      joinSecond (fun a τ => f a τ / 2) = κ ^ 2 * (2 * σ + σ ^ 2) ∧
      (χ x = 1 → κ = 0 →
        joinSecond f = 0 ∧
        (∑ a : Fin 3, (deriv (f a) 0) ^ 2) = 4 * P ^ 2 ∧
        ∀ η : ℝ, 0 < η →
          joinSecond (fun a τ => Real.sqrt (f a τ + η)) ≤
            -Real.sqrt (P + η) + 2 * Real.sqrt η)

/-- The energy and trace Taylor bounds are uniform in the derivatives,
with the displayed quadratic and linear weights. -/
def JoinContTaylor.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∀ v : JoinContField, JoinContRegular R v →
    ∀ (c : Sph 3) (χ : E2 → ℝ), ContDiff ℝ 2 χ →
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ x ∈ joinContRegion R, ∀ d : E2,
      let P := ‖fderiv ℝ v x d‖ ^ 2
      let κ := fderiv ℝ χ x d
      let f := fun a τ => ‖fderiv ℝ (joinContStep v c χ a τ) x d‖ ^ 2
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        |joinMean f ε - P - ε ^ 2 / 6 * joinSecond f| ≤
          C * ε ^ 3 * (P + κ ^ 2)) ∧
      (∀ a : Fin 3, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        |f a τ - P| ≤ C * |τ| * (P + κ ^ 2)) ∧
      (χ x = 1 → κ = 0 →
        ∀ η : ℝ, 0 < η → ∀ ε ∈ Set.Icc (0 : ℝ) (1 / C),
          let g := fun a τ => Real.sqrt (f a τ + η)
          |joinMean g ε - Real.sqrt (P + η) - ε ^ 2 / 6 * joinSecond g| ≤
            C * ε ^ 3 * Real.sqrt P)

/-- C2 drift, replacing P2:L4162–4171. Time-weighted mean of the defect of one spin. -/
def JoinContWeightMean.Stmt : Prop :=
  ∀ t η : ℝ, 0 < t → 0 < η → η ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (c w : Sph 3) (χ : ℝ), χ ∈ Set.Icc (0 : ℝ) 1 → ∀ T ∈ Set.Icc (0 : ℝ) t,
    ∀ ε ∈ Set.Icc (0 : ℝ) 1, ε ^ 2 / 6 ≤ T →
      let f := Real.sqrt (joinDefect c w + η)
      joinTimeWeight χ (T - ε ^ 2 / 6) *
          joinMean (fun a τ => Real.sqrt (joinDefect c (joinCurve c w a χ τ) + η)) ε ≤
        joinTimeWeight χ T * f - ε ^ 2 / 6 * f + ε ^ 2 / 3 * Real.sqrt η + C * ε ^ 3

/-- C2 drift, replacing P2:L4162–4171. Integrated energy mean and the intermediate
energy bound on a measurable portion of the disk. -/
def JoinContEnergyMean.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (v : JoinContField), JoinContRegular R v →
    ∀ (c : Sph 3) (χ : E2 → ℝ), ContDiff ℝ 2 χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ S : Set E2, MeasurableSet S → S ⊆ joinContDisk R →
    let X := ∫ x in S, ‖fderiv ℝ χ x‖ ^ 2
    (∀ ε ∈ Set.Icc (0 : ℝ) 1,
      joinMean (fun a τ => joinContEnergy (joinContStep v c χ a τ) S) ε ≤
        joinContEnergy v S +
          ε ^ 2 / 6 * (∫ x in S, 4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 *
            Real.sqrt (joinDefect c (v x))) + C * ε ^ 3 * (joinContEnergy v S + X)) ∧
    ∀ a : Fin 3, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      |joinContEnergy (joinContStep v c χ a τ) S - joinContEnergy v S| ≤
        C * |τ| * (joinContEnergy v S + X)

/-- C2 drift, replacing P2:L4162–4171. Both trace means on the cutoff plateau. -/
def JoinContTraceMean.Stmt : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R ρ : ℝ), Real.exp ρ < R + 2 → ∀ v : JoinContField, JoinContRegular R v →
    ∀ (c : Sph 3) (χ : E2 → ℝ), ContDiff ℝ 2 χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ θ, χ (joinPolar ρ θ) = 1 ∧ fderiv ℝ χ (joinPolar ρ θ) = 0) →
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / C),
      joinMean (fun a τ => joinTraceEnergy (joinContStep v c χ a τ) ρ) ε ≤
        (1 + C * ε ^ 3) * joinTraceEnergy v ρ ∧
      joinMean (fun a τ => joinTraceDefect (joinContStep v c χ a τ) c ρ η) ε ≤
        (1 - ε ^ 2 / 6) * joinTraceDefect v c ρ η + ε ^ 2 / 6 * (8 * Real.pi * Real.sqrt η) +
          C * ε ^ 3 * (1 + joinTraceEnergy v ρ)

/-- C2 potential drift in its finite time-shift form. It is uniform on the
sublevel, with energy bounded below by zero and η fixed first. -/
def JoinContPotentialTaylor.Stmt : Prop :=
  ∀ R α ν A ρ s B t : ℝ, 0 < α → 0 < ν → 0 < A → 0 < s → 1 ≤ B → 0 < t →
    Real.exp (ρ + 4 * s) < R →
    ∀ (v : JoinContField) (c : Sph 3) (χ : E2 → ℝ),
    JoinContRegular R v →
    ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    tsupport χ ⊆ Metric.ball 0 R →
    (∀ x ∈ closure (joinContBand ρ s), χ x = 1) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (q : JoinContField), JoinContRegular R q → ∀ T ∈ Set.Icc (0 : ℝ) t,
    joinContPotential R α ν A ρ s B η c χ v q T ≤ 1 →
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / C), ε ^ 2 / 6 ≤ T →
      let f := fun a τ => joinContPotential R α ν A ρ s B η c χ v
        (joinContStep q c χ a τ) (T - ε ^ 2 / 6)
      joinMean f ε ≤ joinContPotential R α ν A ρ s B η c χ v q T +
        ε ^ 2 / 6 * K * Real.sqrt η + C * ε ^ 3

/-- A single walk, stopped at the first release. Otherwise the terminal
potential is less than 7/8 and supplies the collar estimates. -/
def JoinContPotentialWalk.Stmt : Prop :=
  ∀ R a b r α ν A ρ s B t : ℝ, 1 ≤ a → a < r → r < b → b < R →
    0 < α → 0 < ν → 0 < A → 0 < s → 1 ≤ B → 0 < t →
    Real.exp (ρ + 4 * s) < b →
    ∀ (v : JoinContField) (c : Sph 3) (χ : E2 → ℝ),
    JoinContRegular R v → JoinContCutoff a r b χ →
    (∀ x ∈ closure (joinContBand ρ s), χ x = 1) →
    joinContPotential R α ν A ρ s B 0 c χ v v t ≤ 3 / 4 →
    ∃ w p, JoinContHomotopy R (joinContAnnulus a b)
      (joinContEnergy v (joinContDisk R) + α) v w p ∧
      (joinContEnergy w (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) - ν ∨
        (joinContEnergy w (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) + 7 * α / 8 ∧
        joinTraceDefect w c ρ 0 ≤ 1 / A ∧ joinTraceEnergy w ρ ≤ 256 * B ∧
        joinContEnergy w (joinContBand ρ s) ≤ 1024 * s * B))

end SigmaModel
