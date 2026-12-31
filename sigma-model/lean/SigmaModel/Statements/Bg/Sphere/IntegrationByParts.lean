module

public import SigmaModel.Statements.Bg.Sphere.Rotations
public import SigmaModel.Statements.Bg.Sphere.Uniform

/-!
# b.rotation-calculus, b.sphere-calculus

e.lift.error, x.s1011.tensors, e.lift.joint, x.s1011.histfield and l.pin.descent
use the weak adjoint in the moved spins only (L3856–3862, L3902–3904, L4050–4056,
L4307–4325). p.cost.forms/iii, l.mob.score and l.mob.trials/iv use the drift
and the vanishing of the score for a global symmetry (L4749, L5416–5474, L5553–5559).
l.scr.pair/ii, e.scr.bracket and l.scr.grid use weighted derivatives of the
log density (L5909–5970, L6024–6032, L6086–6120). The zero potential and unit
coefficient case serves u.model.closable (L7400–7403). For x.s1415.score,
area invariance also gives finite changes of variables (L5731–5734).
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- Adjoint on a site for a smooth test, coefficient and potential. The exterior weight
(w) is integrable and constant when the spin at (x) is varied. This covers fixed
output and exterior multipliers from disintegration at L3862 and L4307–4325.
The two products in the integrals are integrable. Summing gives the array adjoint
with site speeds by multiplying the coefficients by the speeds. Absorb a
normalizing constant into (w). Proof route: `s1011/Carrier3.lean:integral_flow_deriv_eq_zero`
and `SphereUniform.Stmt`, with the exterior factor in the dominating function. -/
def RotationIBP.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (F : (ι → Amb n) → E)
    (U c : (ι → Amb n) → ℝ) (w : Config ι n → ℝ),
    SpinSkew A → ContDiff ℝ 1 F → ContDiff ℝ 1 U → ContDiff ℝ 1 c →
    Integrable w (productUnif ι n) →
    (∀ q r, (∀ y, y ≠ x → q y = r y) → w q = w r) →
    let L := fun q : Config ι n =>
      let p := ambientConfig q
      (w q * Real.exp (-U p) * c p) • rotDeriv x A F p
    let R := fun q : Config ι n =>
      let p := ambientConfig q
      (w q * Real.exp (-U p) * (c p * rotDeriv x A U p - rotDeriv x A c p)) • F p
    Integrable L (productUnif ι n) ∧ Integrable R (productUnif ι n) ∧
      (∫ q, L q ∂productUnif ι n) = ∫ q, R q ∂productUnif ι n

/-- Complex sesquilinear adjoint for the tests of L216–222 and L7400–7403.
The weight has the same integrability and exterior dependence as in
`RotationIBP.Stmt`. The smooth complex coefficient can represent one
component of a one-form, with the test conjugated in the first slot. -/
def RotationIBPComplex.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (F c : (ι → Amb n) → ℂ)
    (U : (ι → Amb n) → ℝ) (w : Config ι n → ℝ),
    SpinSkew A → ContDiff ℝ 1 F → ContDiff ℝ 1 U → ContDiff ℝ 1 c →
    Integrable w (productUnif ι n) →
    (∀ q r, (∀ y, y ≠ x → q y = r y) → w q = w r) →
    let L := fun q : Config ι n =>
      let p := ambientConfig q
      (w q * Real.exp (-U p)) • (star (rotDeriv x A F p) * c p)
    let R := fun q : Config ι n =>
      let p := ambientConfig q
      (w q * Real.exp (-U p)) •
        (star (F p) * (rotDeriv x A U p • c p - rotDeriv x A c p))
    Integrable L (productUnif ι n) ∧ Integrable R (productUnif ι n) ∧
      (∫ q, L q ∂productUnif ι n) = ∫ q, R q ∂productUnif ι n

end SigmaModel.Bg
