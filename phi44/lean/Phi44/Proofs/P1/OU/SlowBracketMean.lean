module

public import Phi44.Proofs.P1.OU.TwoRadiusGradient
import Phi44.Proofs.P1.OU.ResponseEnergy
import Phi44.Proofs.P1.OU.GradientSum
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Mean and total energy of the slow bracket

At each momentum the mean squared gradient of the normalized response
is its inverse response coefficient minus the nonlinear-response
correction of paper line 4960. The means of different modes add
diagonally.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_response_normalized_energy
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (mass g : ℝ) (hg : 0 < g) (j : TorusSite L)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    {r : ℝ} (hr : 0 < r) :
    let μ := torusGibbs L mass g
    let α := responseCoeff μ (wave j) (Z r)
    let W := nonlinearResponse μ (wave j) (Z r)
    1 ≤ α →
    (sqNormField μ (fun φ x => G r φ x / (α : ℂ))).toReal =
      α⁻¹ - (r ^ 2)⁻¹ * (sqNorm μ W).toReal / α ^ 2 := by
  intro μ α W hα
  let X := wave j
  let nx := (sqNorm μ X).toReal
  obtain ⟨hX, hXpos, _⟩ := hEx L mass g hg j
  have hXfin : sqNorm μ X < ⊤ := by
    simpa only [X, sqNorm, ENNReal.rpow_two, ENNReal.toReal_ofNat] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hX.eLpNorm_lt_top
  obtain ⟨hreal, _, _, _, _, hgen⟩ := hId L mass g hg j A Z G hResp r hr
  have hNX : 0 < nx := ENNReal.toReal_pos hXpos.ne' hXfin.ne
  have hEnergy : (∫ φ, ∑ x, ‖G r φ x‖ ^ 2 ∂μ) = α - (r ^ 2)⁻¹ * (sqNorm μ W).toReal :=
    ou_response_gradient_energy (μ := μ) (X := X) (Z := Z r) (G := G r)
      (r := r) hX hNX hreal (by simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using hgen)
  have hLp (x : TorusSite L) : MemLp (fun φ => G r φ x / (α : ℂ)) 2 μ := by
    simp only [div_eq_mul_inv]
    exact ((hResp r hr).2.1.2.1 x).mul_const _
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  rw [← ou_integral_gradient_sq _ hLp]
  simp_rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα₀.le, div_pow, div_eq_mul_inv,
    ← Finset.sum_mul, integral_mul_const, hEnergy]
  field_simp [hα₀.ne']

/-- The diagonal energy formula (line 4960) with the actual coefficients
of the slow superposition. -/
public theorem ou_slow_bracket_mean_eq
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) {r : ℝ} (hr : 0 < r)
    (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (A : TorusSite L → ℝ → ℝ) (Z : TorusSite L → ℝ → TorusField L → ℂ)
    (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : ∀ j ∈ J,
      IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j)) :
    let μ := torusGibbs L mass g
    let α := fun j => responseCoeff μ (wave j) (Z j r)
    let W := fun j => nonlinearResponse μ (wave j) (Z j r)
    (∀ j ∈ J, 1 ≤ α j) →
    (∫ φ, ∑ x, ‖∑ j ∈ J, c j * (G j r φ x / (α j : ℂ))‖ ^ 2 ∂μ) =
      ∑ j ∈ J, ‖c j‖ ^ 2 * ((α j)⁻¹ - (r ^ 2)⁻¹ * (sqNorm μ (W j)).toReal / (α j) ^ 2) := by
  classical
  intro μ α W hα
  let d := fun j (φ : TorusField L) (x : TorusSite L) => G j r φ x / (α j : ℂ)
  have hPhase (j : J) :=
    ou_normalized_response_phase hBridge hH mass g hg hr j.1 (A j.1 r) (Z j.1 r) (G j.1 r)
      (hResp j.1 j.2 r hr)
  choose V hV hP using hPhase
  let V' := fun j : TorusSite L => if hj : j ∈ J then V ⟨j, hj⟩ else 0
  have hV' (j : TorusSite L) (hj : j ∈ J) : MemLp (V' j) 2 μ := by
    simpa only [V', dite_eq_left hj] using hV ⟨j, hj⟩
  have hP' (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) : ∀ᵐ φ ∂μ,
      d j φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (V' j) φ := by
    simpa only [V', dite_eq_left hj] using hP ⟨j, hj⟩ x
  change (∫ φ, ∑ x, ‖∑ j ∈ J, c j * d j φ x‖ ^ 2 ∂μ) = _
  rw [ou_sector_gradient_sq_sum (measurePreserving_torusGibbs_shift mass g) J V' hV' d hP']
  refine Finset.sum_congr rfl fun j hj => congrArg (‖c j‖ ^ 2 * ·) ?_
  exact ou_response_normalized_energy hEx hId mass g hg j (A j) (Z j) (G j) (hResp j hj) hr (hα j hj)

/-- If the torus response coefficient is close to the inverse mobility
and the nonlinear response is small, so is the mean bracket error. -/
public theorem ou_slow_bracket_mean_error {ι : Type*} (J : Finset ι) (c : ι → ℂ)
    (α W : ι → ℝ) {η r E K : ℝ} (hη : 0 < η) (hr : 0 < r)
    (h : ∀ j ∈ J, 1 ≤ α j ∧ |α j - η⁻¹| ≤ E ∧
        0 ≤ W j ∧ W j ≤ (K * r) ^ 2) :
    |(∑ j ∈ J, ‖c j‖ ^ 2 * ((α j)⁻¹ - (r ^ 2)⁻¹ * W j / (α j) ^ 2)) -
        η * ∑ j ∈ J, ‖c j‖ ^ 2| ≤ (η * E + K ^ 2) * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hα, hMob, hW₀, hW⟩ := h j hj
  have hαp : 0 < α j := zero_lt_one.trans_le hα
  have hMob' : |(α j)⁻¹ - η| ≤ η * E := by
    have he : (α j)⁻¹ - η = η * (η⁻¹ - α j) / α j := by field_simp [hη.ne', hαp.ne']
    rw [he, abs_div, abs_of_pos hαp, abs_mul, abs_of_pos hη, abs_sub_comm]
    exact (div_le_self (by positivity) hα).trans (mul_le_mul_of_nonneg_left hMob hη.le)
  have hCorr : (r ^ 2)⁻¹ * W j / (α j) ^ 2 ≤ K ^ 2 := by
    have hPos : 0 ≤ (r ^ 2)⁻¹ * W j := by positivity
    calc
      _ ≤ (r ^ 2)⁻¹ * W j := div_le_self hPos (one_le_pow₀ hα)
      _ ≤ (r ^ 2)⁻¹ * (K * r) ^ 2 := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by field_simp [hr.ne']
  rw [show ‖c j‖ ^ 2 * ((α j)⁻¹ - (r ^ 2)⁻¹ * W j / (α j) ^ 2) - η * ‖c j‖ ^ 2 =
    ‖c j‖ ^ 2 * (((α j)⁻¹ - η) - (r ^ 2)⁻¹ * W j / (α j) ^ 2) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (η * E + K ^ 2)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add hMob' (by rwa [abs_of_nonneg (by positivity)]))) (sq_nonneg _)

end Phi44.Proofs
