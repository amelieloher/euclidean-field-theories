module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# b.sphere-uniform

x.s1415.boxlaw, e.scr.amplitude and u.s89.rp-obs use product area at L5729,
L6003–6009 and L2799. t.spin.variance uses isotropy at L3796–3802.
b.rotation-calculus and b.sphere.moments use invariance for local flows and signs.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- Orthogonal invariance, including coordinate sign changes. Port balaban-lean
(Apache-2.0, `LICENSE`), `Balaban/Model/SphereMeasure.lean:map_sphereIsoMap_toSphere`.
Normalization commutes with the action. The product version follows by
`MeasureTheory.measurePreserving_pi`, also for an empty index type. -/
def SphereUniform.Stmt : Prop :=
  ∀ (n : ℕ) (g : Amb n ≃ₗᵢ[ℝ] Amb n),
    MeasurePreserving (rotSpin g) (sphUnif n) (sphUnif n)

/-- Every nonempty open subset of a spin product has positive area. The restriction
(0<n) gives a probability by `isProbabilityMeasure_sphUnif` from Defs.
The source of open positivity is the instance for `Measure.toSphere` in
Mathlib's `MeasureTheory.Constructions.HaarToSphere`. -/
def SphereUniformSupport.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → (sphUnif n).support = Set.univ ∧
    ∀ {ι : Type*} [Fintype ι], (productUnif ι n).support = Set.univ

/-- The scalar component is one (n)-th of the trace for any isotropic random
vector, as in t.spin.variance at L3796–3802 and the single-plane expectation
at L5385. Apply to the image law of the spin or the equivariant block vector.
The paper supplies bounded spins or a squared-norm moment. -/
def SphereIsotropyTrace.Stmt : Prop :=
  ∀ (n : ℕ) (μ : Measure (Amb n)), Integrable (fun q => ‖q‖ ^ 2) μ →
    (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving g μ μ) →
    ∀ i j : Fin n,
      let f := fun q : Amb n => q i * q j
      Integrable f μ ∧
        (∫ q, f q ∂μ) = if i = j then (∫ q, ‖q‖ ^ 2 ∂μ) / (n : ℝ) else 0

/-- Independent rotations of the sites preserve the product area (L5731, L6151). -/
def ProductRotation.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] (n : ℕ) (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n),
    MeasurePreserving (siteRot g) (productUnif ι n) (productUnif ι n)

end SigmaModel.Bg
