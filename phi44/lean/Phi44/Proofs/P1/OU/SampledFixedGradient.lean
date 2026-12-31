module

public import Phi44.Proofs.P1.OU.SampledGradient
public import Phi44.Proofs.P1.OU.FixedRadiusGradient

/-!
# Comparing the actual sampled gradient with the zero-mode corrector

Apply the fixed-radius gradient estimate to the Poisson coefficients.
The trigonometric polynomial in paper line 4971 is the folded real
sample, and the factor multiplying the normalized gradient is R.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed radius, the L² error of the sampled gradient replacement
is the Fourier-weighted sum of the fixed-radius mode errors. -/
public theorem ou_sampled_fixed_gradient_error
    (hPoisson : TorusPoissonSummation.Stmt) (hBridge : TorusSectorResponseBridge.Stmt)
    (h : SchwartzTestFn) {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    (mass g r : ℝ) (hg : 0 < g) (hr : 0 < r)
    (A : TorusSite L → ℝ) (Z : TorusSite L → TorusField L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (u : TorusSite L → TorusField L → TorusSite L → ℂ)
    (U : TorusSite L → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hZ : ∀ j, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r (A j) (Z j) (G j))
    (hu : ∀ j, IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase j x * Complex.I)) (u j) (U j))
    (J : Finset (TorusSite L)) (E : TorusSite L → ℝ)
    (hE : ∀ j ∈ J,
      |r ^ 2 * A j / responseCoeff (torusGibbs L mass g) (wave j) (Z j) - 1| ≤ E j) :
    let μ := torusGibbs L mass g
    let α := fun j => responseCoeff μ (wave j) (Z j)
    let v := fun φ => u 0 φ 0
    let c := fun j : TorusSite L => (((L : ℂ) ^ 2)⁻¹ * (R : ℂ)) *
      ouAngularFourier h (R • torusMomentumBZ j)
    let a := fun z : Site => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)
    (∀ j ∉ J, c j = 0) →
    (∫ φ, ∑ x, ‖(R : ℂ) * (∑ j ∈ J, c j * (G j φ x / (α j : ℂ))) -
      ouFold (toTorusSite L) a x * torusShift L x v φ‖ ^ 2 ∂μ) ≤
      R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 * ((1 + E j) * (8 * r ^ 2 * momNorm j) + E j) ^ 2 := by
  intro μ α v c a hJ
  let k := (R : ℂ) * ((L : ℂ) ^ 2)⁻¹
  let χ := fun j x : TorusSite L => Complex.exp (wavePhase j x * Complex.I)
  let W := fun (φ : TorusField L) (x : TorusSite L) =>
    (∑ j ∈ J, c j * ((L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)))) -
      (∑ j ∈ J, c j * χ j x) * torusShift L x v φ
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hSum (x : TorusSite L) :
      k * (∑ j ∈ J, c j * χ j x) = ouFold (toTorusSite L) a x := by
    have hh := ou_sampled_gradient_fold hPoisson h hR hband hSupport x
    change k * (∑ j, c j * χ j x) = _ at hh
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [hJ j hj, zero_mul])] at hh
    exact hh
  have hGrad (φ : TorusField L) (x : TorusSite L) :
      (R : ℂ) * (∑ j ∈ J, c j * (G j φ x / (α j : ℂ))) =
        k * (∑ j ∈ J, c j * ((L : ℂ) ^ 2 * (G j φ x / (α j : ℂ)))) := by
    have hk : k * (L : ℂ) ^ 2 = (R : ℂ) := by
      dsimp only [k]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL), mul_one]
    rw [← hk]
    simp only [Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun j _ => by ring
  have he (φ : TorusField L) (x : TorusSite L) :
      (R : ℂ) * (∑ j ∈ J, c j * (G j φ x / (α j : ℂ))) -
        ouFold (toTorusSite L) a x * torusShift L x v φ = k * W φ x := by
    rw [hGrad, ← hSum]
    simp only [W, mul_sub, mul_assoc]
  have hCard : (Fintype.card (TorusSite L) : ℝ) = (L : ℝ) ^ 4 := by
    simp [Fintype.card_pi, Finset.prod_const]
  have hScale : ‖k‖ ^ 2 * (Fintype.card (TorusSite L) : ℝ) = R ^ 2 := by
    rw [hCard]
    simp only [k, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp [hL']
  have hBound := ou_fixed_radius_gradient_error hBridge mass g r hg hr A Z G u U hZ hu J c E hE
  simp_rw [he, norm_mul, mul_pow, ← Finset.mul_sum, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hBound (sq_nonneg ‖k‖)).trans_eq (by rw [← mul_assoc, hScale])

end Phi44.Proofs
