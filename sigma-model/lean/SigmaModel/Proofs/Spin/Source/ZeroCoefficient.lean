module

public import SigmaModel.Proofs.Spin.Source.HarmonicPolynomial
public import SigmaModel.Proofs.Spin.ActionExpansion.Chart

/-!
# The constant coefficient of the selected harmonic
L3475–L3485. A row whose mass is one has constant coefficient equal to
the pole harmonic, so the normalized mean expansion can subtract it.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinActionExpansion

/-- The degree-zero Taylor coefficient is exactly the harmonic at the pole. -/
theorem harmonic_jet_zero {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (σ : ℝ)
    (p : X → ℝ) (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ) :
    spinHarmonicJet (l := l) e σ p 0 z = harmonic l (e : Amb n) := by
  classical
  have hread (x : X) : spinChartReadAmbient e 0 σ z x = e := by
    unfold spinChartReadAmbient spinChartPoint
    simp only [zero_smul, spinGraphChart, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Real.sqrt_one, one_smul, Submodule.coe_zero, add_zero]
    exact dite_eq_left e.property
  unfold spinHarmonicJet
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero]
  simp_rw [hread]
  unfold spinLinear
  rw [← Finset.sum_smul, hp, one_smul]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  change selector ‖(e : Amb n)‖ • harmonic l (e : Amb n) = harmonic l (e : Amb n)
  rw [he, SelectorFlatDeriv.proof.2.2.2.1 _ (by norm_num), one_smul]

/-- A degree-zero polynomial is determined by its value at the origin. -/
theorem harmonic_polynomial_zero {X : Type} [Fintype X] {n l : ℕ} (e : Sph n)
    (σ : ℝ) (hσ : 0 < σ) (p : X → ℝ) (hp : ∑ x, p x = 1)
    (A : (Fin l → Fin n) → (Fin 0 → X × Fin n) → ℝ)
    (hA : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A j) z = spinHarmonicJet (l := l) e σ p 0 z j)
    (z : X × Fin n → ℝ) : vectorWickEval A z = harmonic l (e : Amb n) := by
  have h0 (x : X) : ‖(WithLp.toLp 2 fun j : Fin n => (0 : X × Fin n → ℝ) (x,j)
      : Amb n)‖ < σ ^ 20 := by
    change ‖(0 : Amb n)‖ < σ ^ 20
    simpa using pow_pos hσ 20
  ext j
  have H := hA j 0 h0
  rw [harmonic_jet_zero e σ p hp 0] at H
  change spinWickEval (A j) z = _
  simpa only [spinWickEval, Fin.isValue, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using H

end SigmaModel.SpinSource
