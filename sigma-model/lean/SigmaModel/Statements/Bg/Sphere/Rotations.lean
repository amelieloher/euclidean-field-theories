module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# b.rotation-calculus

b.difference-derivative and p.loc.derivatives/i,ii use ordered derivatives on rotation
flows (L2859–2876, L3002–3021). l.loc.prefix/ii bounds them (L2740–2760).
e.lift.offset uses the cross-site bracket (L4086–4109). e.pin.diagonal differentiates
the horizontal projection and e.pin.bracket and u.s1011.wedge-div use the bracket
with the sign of L4337 (L4334–4355). p.spin.div/ii uses the horizontal lift at
L3308–3317 and L3358–3371. b.rot-deriv-bounds uses the same ordered derivatives.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel.Bg

/-- Lie bracket of ambient linear rotation fields, acting on a test. The
C² premise at L4337 and in the ordered differences supplies Hessian symmetry.
The two operators commute at distinct sites. Scratch source
`s1011/Carrier2.lean:rot_comm`. -/
def RotationCalculus.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (x y : ι) (A B : Amb n →L[ℝ] Amb n) (F : (ι → Amb n) → E),
    ContDiff ℝ 2 F → ∀ q,
      rotDeriv x A (rotDeriv y B F) q - rotDeriv y B (rotDeriv x A F) q =
        if x = y then rotDeriv x (B * A - A * B) F q else 0

/-- The skew generator exponentiates to an orthogonal one-parameter group.
The ambient exponential gives both its higher derivatives and an explicit flow
for the difference quotients. Skewness comes from the coordinate generators,
or from the horizontal lift in L594. -/
def RotationFlow.Stmt : Prop :=
  ∀ (n : ℕ) (A : Amb n →L[ℝ] Amb n), SpinSkew A →
    ∃ g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n,
      (∀ t v, g t v = NormedSpace.exp (t • A) v) ∧
      (∀ v, g 0 v = v) ∧
      (∀ s t v, g (s + t) v = g s (g t v)) ∧
      (∀ t v, HasDerivAt (fun s => g s v) (A (g t v)) t)

/-- Covariance of rotation differentiation for independent site rotations.
The images of the generators are conjugated by the corresponding site isometry
(L3010, L4355, L5553–5559). The same formula applies to common rotations. -/
def RotationCovariance.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (x : ι) (A : Amb n →L[ℝ] Amb n)
    (F : (ι → Amb n) → E), ContDiff ℝ 1 F → ∀ q,
      rotDeriv x A (fun v => F (fun y => g y (v y))) q =
        rotDeriv x (((g x).toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
          (g x).symm.toContinuousLinearEquiv.toContinuousLinearMap) F (fun y => g y (q y))

end SigmaModel.Bg
