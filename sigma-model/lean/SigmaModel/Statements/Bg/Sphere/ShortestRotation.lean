module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# b.shortest-rotation

l.lift.resample uses the exact operator distance to the identity and the image
of the first spin (L3830). u.s1011.pin-source uses a smooth local frame O_v
(L4400–4434). e.pin.transport requires a smooth cutoff of this rotation
with a uniform chord bound (L4610–4617).
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel.Bg

noncomputable section

/-- The plane rotation (I-(a+b)(a+b)^*/(1+a\cdot b)+2ba^*),
read on unit vectors with dot product greater than minus one. -/
def shortestRotation {n : ℕ} (a b : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) -
    (1 + inner ℝ a b)⁻¹ • (innerSL ℝ (a + b)).smulRight (a + b) +
    (2 : ℝ) • (innerSL ℝ a).smulRight b

/-- The operator norm of the difference is the chord, including on the diagonal.
Orthogonality and determinant one give the rotations needed at L3830 and L4407.
The nonantipodal premise is supplied by the small chord in L4407 and L4610.
The antipodal pair in the coupling at L3830 uses `ShortestRotationCoupling.Stmt`. -/
def ShortestRotation.Stmt : Prop :=
  ∀ (n : ℕ) (a b : Sph n), -1 < inner ℝ (a : Amb n) (b : Amb n) →
    let R := shortestRotation a b
    (∀ v, ‖R v‖ = ‖v‖) ∧ R a = (b : Amb n) ∧ (spinMatrix R).det = 1 ∧
    ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ = dist a b ∧
    ∀ v, inner ℝ (a : Amb n) v = 0 → inner ℝ (b : Amb n) v = 0 → R v = v

/-- Smoothness on the literal domain of the formula, including the diagonal. -/
def ShortestRotationSmooth.Stmt : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ ∞
    (fun p : Amb n × Amb n => shortestRotation p.1 p.2)
    {p | -1 < inner ℝ p.1 p.2}

/-- Smooth localization for L4610–4617. The cutoff scale is at most 1/4,
as ensured by the small chord bound there. Interpolating the target along the
normalized chord gives the same near-diagonal rotation and the required bounds.
The factor 2 is independent of dimension and of the cutoff scale. -/
def ShortestRotationCutoff.Stmt : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
    ∃ R : Amb n × Amb n → Amb n →L[ℝ] Amb n, ContDiff ℝ ∞ R ∧
      ∀ a b : Sph n,
        let S := R (a, b)
        (∀ v, ‖S v‖ = ‖v‖) ∧ (spinMatrix S).det = 1 ∧
        (dist a b ≤ δ → S = shortestRotation a b) ∧
        (2 * δ ≤ dist a b → S = ContinuousLinearMap.id ℝ (Amb n)) ∧
        ‖S - ContinuousLinearMap.id ℝ (Amb n)‖ ≤ 2 * min δ (dist a b) ∧
        ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n), R (rotSpin g a, rotSpin g b) (g v) = g (S v)

/-- Measurable common rotation for the coupling at L3830, also at opposite
directions. At an antipodal pair use the half turn in a plane through the first
spin and the normalized projection of the first admissible coordinate axis.
The dimension assumption comes from L198. -/
def ShortestRotationCoupling.Stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ S : Sph n × Sph n → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, Measurable fun p => S p i j) ∧
      ∀ a b : Sph n,
        let M := S (a, b)
        let R := (Matrix.toEuclideanLin (𝕜 := ℝ) M).toContinuousLinearMap
        (∀ v, ‖R v‖ = ‖v‖) ∧ M.det = 1 ∧ R a = (b : Amb n) ∧
        ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ = dist a b ∧
        (-1 < inner ℝ (a : Amb n) (b : Amb n) → R = shortestRotation a b)

end

end SigmaModel.Bg
