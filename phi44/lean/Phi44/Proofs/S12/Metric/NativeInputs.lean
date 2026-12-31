module

public import Phi44.Proofs.S12.Metric.TunedWindow
public import Phi44.Proofs.S12.Metric.ReferenceAlgebra
public import Phi44.Proofs.S12.Metric.NativeLaw
public import Phi44.Proofs.S12.Metric.NativeFormStep
import Phi44.Proofs.S12.Metric.MeanBilinear
import Phi44.Proofs.S7b.Shift.LinkPrep

/-!
# Native reading of the level quantities

The two sides of a single renormalization step use equal but
syntactically distinct lattice sizes. The mean Hessian estimate and
the polynomial and exponential moments all pass through this equality.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

/-- Symmetry of the integrated Hessian and polarization give the
mixed-vector bound used in the mean-link equation. -/
public theorem metric_mean_hessian_bilinear {b N : ℕ} [NeZero b] [NeZero N]
    (j : ℕ) {ν t A : ℝ} (hν : 0 < ν) (ht : 0 < t) (hA : 0 ≤ A)
    {V : TorusField (b * N) → ℝ} (hV : ContDiff ℝ ∞ V)
    (μ : Measure (TorusField (b * N)))
    (h : ∀ v : TorusField (b * N),
      |v ⬝ᵥ ((Matrix.of (fun x y => ∫ φ, hessian V φ x y ∂μ) -
        (refCov b j (b * N) ν t)⁻¹) *ᵥ v)| ≤ A * ∑ x, v x ^ 2) :
    MetricBilinearBound
      (Matrix.of (fun x y => ∫ φ, hessian V φ x y ∂μ) - (refCov b j (b * N) ν t)⁻¹) A := by
  apply metric_bilinear_of_quadratic _ _ hA h
  apply Matrix.IsSymm.sub _ (metric_reference_algebra (N := N) j hν ht).1
  apply Matrix.IsSymm.ext
  intro x y
  simp only [Matrix.of_apply]
  congr 1
  funext φ
  exact (shift_hessian_symm hV φ).apply x y

/-- Move a transported form's regularity bound to its native side. -/
public theorem metric_regular_form_transport {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (Q : TorusField N' → Matrix (TorusSite N') (TorusSite N') ℝ)
    (hQ : ∃ K a : ℝ, ∀ x y, ContDiff ℝ 1 (fun φ => Q φ x y) ∧
      ∀ φ, |Q φ x y| + ‖fderiv ℝ (fun ψ => Q ψ x y) φ‖ ≤ K * exp (a * ‖φ‖)) :
    ∃ K a : ℝ, ∀ x y, ContDiff ℝ 1 (fun φ => metric_native_form h Q φ x y) ∧
      ∀ φ, |metric_native_form h Q φ x y| + ‖fderiv ℝ (fun ψ => metric_native_form h Q ψ x y) φ‖ ≤
        K * exp (a * ‖φ‖) := by
  subst N'
  exact hQ

/-- Quadratic mean bounds pass from the level law to the same Gibbs
law in the native type. -/
public theorem metric_quadratic_hessian_transport {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (j : ℕ) (ν t A : ℝ) (V : TorusField N → ℝ)
    (hA : ∀ v : TorusField N, |v ⬝ᵥ ((Matrix.of (fun x y =>
        ∫ φ, hessian V φ x y ∂gibbsLaw V) - (refCov b j N ν t)⁻¹) *ᵥ v)| ≤ A * ∑ x, v x ^ 2) :
    ∀ v : TorusField N', |v ⬝ᵥ ((Matrix.of (fun x y =>
        ∫ φ, hessian (transportEnergy h V) φ x y ∂gibbsLaw (transportEnergy h V)) -
        (refCov b j N' ν t)⁻¹) *ᵥ v)| ≤ A * ∑ x, v x ^ 2 := by
  subst N'
  exact hA

/-- First and second exponential site moments of a Gibbs law also
pass to the native type with the same constants. -/
public theorem metric_site_moments_transport {N N' : ℕ} [NeZero N] [NeZero N']
    (h : N = N') (V : TorusField N → ℝ) (t E F : ℝ)
    (hE : ∀ u : TorusSite N,
      (Integrable (fun φ => exp (t * |φ u|)) (gibbsLaw V) ∧
        ∫ φ, exp (t * |φ u|) ∂gibbsLaw V ≤ E) ∧
      MemLp (fun φ => exp (t * |φ u|)) 2 (gibbsLaw V) ∧
        lpNorm (fun φ => exp (t * |φ u|)) 2 (gibbsLaw V) ≤ F) :
    ∀ u : TorusSite N',
      (Integrable (fun φ => exp (t * |φ u|)) (gibbsLaw (transportEnergy h V)) ∧
        ∫ φ, exp (t * |φ u|) ∂gibbsLaw (transportEnergy h V) ≤ E) ∧
      MemLp (fun φ => exp (t * |φ u|)) 2 (gibbsLaw (transportEnergy h V)) ∧
        lpNorm (fun φ => exp (t * |φ u|)) 2 (gibbsLaw (transportEnergy h V)) ≤ F := by
  subst N'
  exact hE

end Phi44.Proofs
