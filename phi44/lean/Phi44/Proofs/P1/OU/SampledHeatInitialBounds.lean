module

public import Phi44.Proofs.P1.OU.SampledInitialHeat

/-!
# Annular bounds for the initial heat piece

The common Fourier annulus places every coefficient with nonzero
support in the region of the inverse variance estimate. This gives
both the rate lower bound and the variance upper bound.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- A sampled heat piece has no coefficient outside the grid annulus
of the original observations. -/
public theorem ou_sampled_heat_zero_off_annulus
    (f : ℕ → SchwartzTestFn) (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ)
    {R a : ℝ} (hR : 0 < R)
    (hSupport : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹)
    (j : TorusSite L)
    (hj : ¬(torusMomentumBZ j ∈ brillouinZone ∧ euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹))
    (k : ℕ) (s : ℝ) :
    ouHeatPiece t K (d j) (fun l => ouSampledCoeff (f l) R j) k s = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  have he : ouSampledCoeff (f l) R j = 0 := by
    by_contra hn
    exact hj (ou_sampled_annular_support (f l) hR (hSupport l (Finset.mem_filter.mp hl).1) hn)
  simp only [he, smul_zero]

/-- Inverting the lower bound on the inverse variance gives the
observation-scale upper bound used for the initial coefficient sum. -/
public theorem ou_annular_variance_bound {x p ν a R : ℝ} (hx : 0 ≤ x)
    (hν : 0 < ν) (ha : 0 < a) (hR : 0 < R) (hp : a / R ≤ p)
    (hInv : ν / 2 * p ^ 2 ≤ x⁻¹) :
    x ≤ (Real.sqrt ((ν / 2 * a ^ 2)⁻¹)) ^ 2 * R ^ 2 := by
  let V := ν / 2 * a ^ 2
  have hV : 0 < V := by dsimp [V]; positivity
  have hFirst : 0 < V / R ^ 2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha.le hR.le) hp 2) (by positivity : 0 ≤ ν / 2)
  have he : ν / 2 * (a / R) ^ 2 = V / R ^ 2 := by rw [div_pow, mul_div_assoc]
  have h₂ : V / R ^ 2 ≤ x⁻¹ := (he ▸ h₁).trans hInv
  have hx' : 0 < x := by
    by_contra! h
    have hh := le_antisymm h hx
    rw [hh, inv_zero] at h₂
    exact hFirst.not_ge h₂
  rw [Real.sq_sqrt (inv_nonneg.mpr hV.le)]
  calc
    x ≤ (V / R ^ 2)⁻¹ := (le_inv_comm₀ hx' hFirst).mpr h₂
    _ = _ := by simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_comm]

end Phi44.Proofs
