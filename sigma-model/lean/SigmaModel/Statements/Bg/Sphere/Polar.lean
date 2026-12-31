module

public import SigmaModel.Defs.Observations

/-!
# b.sphere-polar

l.lift.resample at L3836–3839 uses the mean chord under the spherical output
noise to compare two densities. u.s45.selector uses the same area estimate for
the normalizer at L769–775. The density is `outputDensity` from Defs.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- Mean chord of the spherical noise. The constant (C) depends only on the
ambient dimension (n). The positive strength (bge1) comes from L3832–3836.
For (n=1) the same estimate holds for the two-point sphere. The original
unnormalized density has positive integral, since the sphere has mass one. -/
def SpherePolar.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ℝ), 1 ≤ b → ∀ v : Sph n,
      let f := fun q : Sph n => outputDensity b v q * dist v q
      Integrable f (sphUnif n) ∧
      (∫ q, f q ∂sphUnif n) ≤ C / Real.sqrt b

/-- Uniform upper and lower estimates on the noise normalizer at L773–775.
The positive constants (c,C) depend only on (n). The integrand is continuous
and bounded by one on a probability space. The exponent is zero on the two-point sphere. -/
def SpherePolarNormalizer.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (b : ℝ), 1 ≤ b → ∀ v : Sph n,
      let z := ∫ q : Sph n, Real.exp (-b * dist v q ^ 2 / 2) ∂sphUnif n
      c * b ^ (-(↑(n - 1) : ℝ) / 2) ≤ z ∧ z ≤ C * b ^ (-(↑(n - 1) : ℝ) / 2)

/-- Differentiation in the pole along a path of unit spins. The normalizer is
constant by sphere invariance. At L3836–3839 the caller uses a unit-speed arc,
with (bge1) supplied by the strength estimate of L3832. The constant (C)
depends only on (n) and arises from the mean chord in `SpherePolar.Stmt`. -/
def SphereNoiseDerivative.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ℝ), 1 ≤ b → ∀ (v : ℝ → Sph n) (w : Amb n),
      HasDerivAt (fun t => (v t : Amb n)) w 0 →
      let D := fun q : Sph n => b * inner ℝ w (q : Amb n) * outputDensity b (v 0) q
      (∀ q, HasDerivAt (fun t => outputDensity b (v t) q) (D q) 0) ∧
      Integrable D (sphUnif n) ∧
      (∫ q, |D q| ∂sphUnif n) ≤ C * Real.sqrt b * ‖w‖

end SigmaModel.Bg
