module

public import SigmaModel.Defs.Geom.Profile
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# b.del.halfIntegerSum and b.del.profile, P2:L3960–3976

The half-integer shift is essential: sites lie at half-integers about a face,
and the two-dimensional sum counts positive coordinate bonds once.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Positive Gaussian mixture and the alternating shifted Poisson corrections.
The strict exponent ensures summability and integrability. -/
def HalfIntegerPowerSum.Stmt : Prop :=
  ∀ (v p : ℝ), 0 < v → 1 / 2 < p →
    let f := fun x : ℝ => (v + x ^ 2) ^ (-p)
    Summable (fun l : ℤ => f ((l : ℝ) + 1 / 2)) ∧ Integrable f ∧
    (∑' l : ℤ, f ((l : ℝ) + 1 / 2)) ≤ ∫ x, f x

/-- P2:L3964–3970: the row partial fractions after summing,
with the vanishing boundary terms made explicit by summability. -/
def HalfIntegerBondRow.Stmt : Prop :=
  ∀ (v : ℝ), 0 < v →
    let A := fun l : ℤ => v + ((l : ℝ) + 1 / 2) ^ 2
    Summable (fun l : ℤ => (A l * A (l + 1))⁻¹) ∧
    Summable (fun l : ℤ => (A l)⁻¹) ∧
    (∑' l : ℤ, (A l * A (l + 1))⁻¹) =
      2 / (1 + 4 * v) * ∑' l : ℤ, (A l)⁻¹

/-- P2:L3970–3974. The entire uncut sphere costs at most 4π at every
microscopic scale, including the start t=0. -/
def InsertionUncutLatticeEnergy.Stmt : Prop :=
  ∀ (t : ℝ), 0 ≤ t →
    let q := insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2)
    let e := fun x : ℤ × ℤ => (‖q (faceSite x) - q (faceSite (x.1 + 1, x.2))‖ ^ 2 +
      ‖q (faceSite x) - q (faceSite (x.1, x.2 + 1))‖ ^ 2) / 2
    Summable e ∧ (∑' x, e x) ≤ 4 * Real.pi

/-- P2:L3976, L3997. Cutoff radius D*s is held fixed as t grows from zero.
The cutoff costs O(D⁻²); the path is differentiable at the lattice sites, with a speed bound
uniform at fixed s,D, including the initial time. -/
def InsertionCutLatticeEnergy.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∃ C : ℝ, 0 < C ∧
    ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s → ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        let q := insertionProfile ψ (D * s) t (ContinuousLinearEquiv.refl ℝ E2)
        let e := fun x : ℤ × ℤ => (‖q (faceSite x) - q (faceSite (x.1 + 1, x.2))‖ ^ 2 +
          ‖q (faceSite x) - q (faceSite (x.1, x.2 + 1))‖ ^ 2) / 2
        (∀ x, ‖q (faceSite x)‖ = 1 ∧
          DifferentiableAt ℝ (fun u => insertionProfile ψ (D * s) u
            (ContinuousLinearEquiv.refl ℝ E2) (faceSite x)) t ∧
          ‖deriv (fun u => insertionProfile ψ (D * s) u
            (ContinuousLinearEquiv.refl ℝ E2) (faceSite x)) t‖ ≤ M) ∧
        Summable e ∧ (∑' x, e x) ≤ 4 * Real.pi + C / D ^ 2

end SigmaModel
