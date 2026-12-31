module

public import KPZ.Proofs.Sec07.Skew.TimeKernel
public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Skew.Cyclic
import KPZ.Proofs.Foundations.LinearField.Torus
import Mathlib.Algebra.BigOperators.Fin

/-! The numerical coefficient in Steps 2 and 3 of the proof of Lemma 7.4. The lattice
parameters are the two directional modes. The radial mode is their negative sum. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

/-- The nonnegative Fourier transform of the rescaled autocorrelation. -/
@[expose] public noncomputable def cutoffFactor (η : Mollifier) (d : ℝ) (k : Plane) : ℝ :=
  cosineTransform η (d • k) ^ 2

/-- Two contracted gradient modes, including the two covariance cutoff factors. -/
@[expose] public noncomputable def contractedPair (η : Mollifier) (d : ℝ) (p q : Plane) : ℝ :=
  -⟪p,q⟫_ℝ * cutoffFactor η d p * cutoffFactor η d q

/-- The three factors of the bump in the product of Fourier test numerators. -/
@[expose] public noncomputable def bumpProduct (ψ : MatrixBump) (k p q : Plane) : ℝ :=
  (cosineTransform ψ.val k * cosineTransform ψ.val p * cosineTransform ψ.val q) ^ 2

/-- The sum of the three squared frequencies, as in Step 2 of the proof of Lemma 7.4. -/
@[expose] public noncomputable def totalFrequencySq (k p q : Plane) : ℝ :=
  ‖k‖ ^ 2 + ‖p‖ ^ 2 + ‖q‖ ^ 2

/-- The summand of (7.6) before its time multiplier and the factor l⁻⁴. -/
@[expose] public noncomputable def currentWeight (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) : ℝ :=
  let γk := contractedPair η d p q
  let γp := contractedPair η d q k
  let γq := contractedPair η d k p
  bumpProduct ψ k p q * (2 * ‖k‖ ^ 2 * γk / totalFrequencySq k p q) *
    (‖p‖ ^ 2 * (γk - γp) + ‖q‖ ^ 2 * (γk - γq))

/-- The nonnegative summand in the cyclically averaged formula,
Step 3 of the proof of Lemma 7.4. -/
@[expose] public noncomputable def cyclicWeight (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) : ℝ :=
  let γk := contractedPair η d p q
  let γp := contractedPair η d q k
  let γq := contractedPair η d k p
  (2 * bumpProduct ψ k p q / (3 * totalFrequencySq k p q)) *
    (‖k‖ ^ 2 * ‖p‖ ^ 2 * (γk - γp) ^ 2 + ‖p‖ ^ 2 * ‖q‖ ^ 2 * (γp - γq) ^ 2 +
      ‖q‖ ^ 2 * ‖k‖ ^ 2 * (γq - γk) ^ 2)

public theorem cyclicWeight_nonneg (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) : 0 ≤ cyclicWeight η ψ d k p q := by
  unfold cyclicWeight bumpProduct totalFrequencySq
  positivity

private theorem currentWeight_cyclic (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) :
    (currentWeight η ψ d k p q + currentWeight η ψ d p q k + currentWeight η ψ d q k p) / 3 =
      cyclicWeight η ψ d k p q := by
  have hb₁ : bumpProduct ψ p q k = bumpProduct ψ k p q := by unfold bumpProduct; ring
  have hb₂ : bumpProduct ψ q k p = bumpProduct ψ k p q := by unfold bumpProduct; ring
  have hM₁ : totalFrequencySq p q k = totalFrequencySq k p q := by unfold totalFrequencySq; ring
  have hM₂ : totalFrequencySq q k p = totalFrequencySq k p q := by unfold totalFrequencySq; ring
  dsimp only [currentWeight, cyclicWeight]
  rw [hb₁, hb₂, hM₁, hM₂, div_eq_mul_inv (2 * bumpProduct ψ k p q),
    mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

private def cycleModes : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃ ((Fin 2 → ℤ) × (Fin 2 → ℤ)) where
  toFun u := (u.2, -(u.1+u.2))
  invFun u := (-(u.1+u.2), u.1)
  left_inv := fun u => Prod.ext (by dsimp only; abel) rfl
  right_inv := fun u => Prod.ext rfl (by dsimp only; abel)

/-- The unweighted sum in (7.6) equals the sum of nonnegative cyclic
weights. The summability assumption ensures all three cyclic changes of variables
are valid for the ordinary real sum. -/
public theorem tsum_currentWeight_eq_cyclic (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞)
    (h : Summable (fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      currentWeight η ψ d (angularFrequency l (-(u.1+u.2)))
        (angularFrequency l u.1) (angularFrequency l u.2))) :
    let k := angularFrequency l
    (∑' u : (Fin 2 → ℤ) × (Fin 2 → ℤ), currentWeight η ψ d (k (-(u.1+u.2))) (k u.1) (k u.2)) =
      ∑' u : (Fin 2 → ℤ) × (Fin 2 → ℤ), cyclicWeight η ψ d (k (-(u.1+u.2))) (k u.1) (k u.2) := by
  let k := angularFrequency l
  let a := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
    currentWeight η ψ d (k (-(u.1+u.2))) (k u.1) (k u.2)
  have hc : Summable (a ∘ cycleModes) := cycleModes.summable_iff.mpr h
  have hc' : Summable ((a ∘ cycleModes) ∘ cycleModes) := cycleModes.summable_iff.mpr hc
  change (∑' u, a u) = _
  have he (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
      cyclicWeight η ψ d (k (-(u.1+u.2))) (k u.1) (k u.2) =
        (a u + (a ∘ cycleModes) u + ((a ∘ cycleModes) ∘ cycleModes) u) / 3 := by
    have hu : -(u.2 + -(u.1 + u.2)) = u.1 := by abel
    have hv : -(-(u.1 + u.2) + u.1) = u.2 := by abel
    simp only [Function.comp_apply, a, cycleModes, Equiv.coe_fn_mk, hu, hv]
    exact (currentWeight_cyclic η ψ d _ _ _).symm
  calc
    _ = ∑' u, (a u + (a ∘ cycleModes) u + ((a ∘ cycleModes) ∘ cycleModes) u) / 3 := by
      simp only [div_eq_mul_inv]
      have hc₁ : (∑' u, (a ∘ cycleModes) u) = ∑' u, a u := cycleModes.tsum_eq a
      have hc₂ : (∑' u, ((a ∘ cycleModes) ∘ cycleModes) u) = ∑' u, (a ∘ cycleModes) u :=
        cycleModes.tsum_eq (a ∘ cycleModes)
      rw [tsum_mul_right, (h.add hc).tsum_add hc', h.tsum_add hc, hc₂, hc₁]
      ring
    _ = _ := (tsum_congr he).symm

end KPZ.Skew
