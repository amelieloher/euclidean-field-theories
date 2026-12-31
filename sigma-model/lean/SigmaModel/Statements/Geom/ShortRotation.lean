module

public import SigmaModel.Statements.Bg.Sphere.ShortestRotation

/-!
# b.tilt.shortrotation, P2:L5590–5610, L5644–5647, L5656

Bg.ShortestRotationCoupling supplies a measurable plane rotation, also at
antipodes. The estimates here apply to that rotation for either choice of plane
at antipodes, using only its norm and its action on the pole.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-- P2:L5644–5647. Projection of the rotated chord noise loses an additional
small factor. At antipodes the direct operator norm bound suffices. -/
def ShortRotationProjectedNoise.Stmt : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (u u' v w : Sph n) (O : Amb n →L[ℝ] Amb n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb n) (u' : Amb n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb n) - (u : Amb n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb n)) η)‖ ≤
        C * a * ‖η‖ * (‖η‖ + a + dist u v)

/-- P2:L5605–5609 and L5656. Normalized mean chord identity, and reconstruction
of a chord from its tangent projection with a cubic error. -/
def SpinChordProjection.Stmt : Prop :=
  ∀ (n : ℕ) (u v : Sph n),
    (∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      ‖r • (u : Amb n) - s • (v : Amb n)‖ ^ 2 =
        (r - s) ^ 2 + r * s * dist u v ^ 2) ∧
    let e := (u : Amb n) - (v : Amb n)
    ‖e‖ ≤ 2 * ‖Bg.spinProj v e‖ + ‖e‖ ^ 3

/-- P2:L5594, L5598–5603. The radial cutoff may be any measurable multiplier
between zero and one, equal to one on a fixed chord neighbourhood of zero.
The normalizer is positive and the integral of the p-th chord moment is finite. -/
def CutoffSphereNoiseMoment.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (p r : ℝ), 1 ≤ p → 0 < r → r ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), (r ^ 2)⁻¹ ≤ B →
      ∀ (χ : ℝ → ℝ), Measurable χ →
        (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) → (∀ s ∈ Set.Icc 0 r, χ s = 1) →
      ∀ u : Sph n,
        let f := fun w : Sph n => Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w)
        let g := fun w : Sph n => f w * dist u w ^ p
        Integrable f (sphUnif n) ∧ Integrable g (sphUnif n) ∧
        0 < (∫ w, f w ∂sphUnif n) ∧
        (∫ w, g w ∂sphUnif n) / (∫ w, f w ∂sphUnif n) ≤ C * B ^ (-p / 2)

end SigmaModel
