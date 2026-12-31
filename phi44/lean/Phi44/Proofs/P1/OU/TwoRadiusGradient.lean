module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.P1.OU.GradientSum
import Phi44.Proofs.P1.OU.NormalizedFieldIncrement
import Phi44.Proofs.P1.OU.ResponseEnergy
import Phi44.Proofs.P1.OU.ResponseWitnesses
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Comparing the slow gradients at two radii

At each momentum, (e.increment) controls the unnormalized gradient
and the response energy controls the subsequent normalization.
The momentum sectors add diagonally in the field energy of the slow sum.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At each positive radius a normalized response gradient is a
momentum character times the translate of an L² site function. -/
public theorem ou_normalized_response_phase
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) {s : ℝ} (hs : 0 < s) (j : TorusSite L)
    (A : ℝ) (Z : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ)
    (hResp : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) s A Z G) :
    let μ := torusGibbs L mass g
    let α := responseCoeff μ (wave j) Z
    ∃ V : TorusField L → ℂ, MemLp V 2 μ ∧ ∀ x, ∀ᵐ φ ∂μ,
      G φ x / (α : ℂ) = Complex.exp (wavePhase j x * Complex.I) * torusShift L x V φ := by
  intro μ α
  obtain ⟨u, Gu, hu, _⟩ := ou_phased_resolvents (L := L) hH mass g hg s hs
  let c := (((L : ℂ) ^ 2)⁻¹ * (((s ^ 2 * A : ℝ) : ℂ) / (α : ℂ)))
  refine ⟨fun φ => c * u j φ 0, ((hu j).2.2.1 0).1.1.const_mul _, fun x => ?_⟩
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  filter_upwards [ou_normalized_response_gradient hBridge mass g hg s hs j A Z G hResp
    (u j) (Gu j) (hu j) x] with φ hh
  change _ = _ at hh
  calc
    _ = ((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2 * (G φ x / (α : ℂ))) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL), one_mul]
    _ = _ := by
      rw [hh]
      dsimp only [c, torusShift]
      ring

private theorem ou_response_energy_upper (hExist : ResponseFamily.ExistsUnique.Stmt)
    (hId : ResponseIdentities.Stmt) (mass g : ℝ) (hg : 0 < g) (j : TorusSite L)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    {r : ℝ} (hr : 0 < r) :
    (sqNormField (torusGibbs L mass g) (G r)).toReal ≤
      responseCoeff (torusGibbs L mass g) (wave j) (Z r) := by
  let μ := torusGibbs L mass g
  let X := wave j
  let W := nonlinearResponse μ X (Z r)
  let α := responseCoeff μ X (Z r)
  let nx := (sqNorm μ X).toReal
  change (sqNormField μ (G r)).toReal ≤ α
  obtain ⟨hX, hXpos, _⟩ := hExist L mass g hg j
  have hXfin : sqNorm μ X < ⊤ := by
    simpa only [X, sqNorm, ENNReal.rpow_two, ENNReal.toReal_ofNat] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hX.eLpNorm_lt_top
  obtain ⟨hreal, _, _, _, _, hgen⟩ := hId L mass g hg j A Z G hResp r hr
  have hNX : 0 < nx := ENNReal.toReal_pos hXpos.ne' hXfin.ne
  have hEnergy : (∫ φ, ∑ x, ‖G r φ x‖ ^ 2 ∂μ) = α - (r ^ 2)⁻¹ * (sqNorm μ W).toReal :=
    ou_response_gradient_energy (μ := μ) (X := X) (Z := Z r) (G := G r)
      (r := r) hX hNX hreal (by simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using hgen)
  have hLp (x : TorusSite L) : MemLp (fun φ => G r φ x) 2 μ := (hResp r hr).2.1.2.1 x
  have hN : 0 ≤ (r ^ 2)⁻¹ * (sqNorm μ W).toReal :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) ENNReal.toReal_nonneg
  exact (ou_integral_gradient_sq _ hLp).symm.trans_le (hEnergy.trans_le (sub_le_self _ hN))

/-- At fixed volume the gradient increment for a finite sum of normalized
responses costs at most four times the coefficient increment times the
squared coefficient norm. -/
public theorem ou_two_radius_slow_gradient_le
    (hExist : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (A : TorusSite L → ℝ → ℝ) (Z : TorusSite L → ℝ → TorusField L → ℂ)
    (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : ∀ j ∈ J,
      IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j))
    (B : ℝ) :
    let μ := torusGibbs L mass g
    let α := fun j u => responseCoeff μ (wave j) (Z j u)
    let d := fun j φ x => G j s φ x / (α j s : ℂ) - G j r φ x / (α j r : ℂ)
    (∀ j ∈ J, 1 ≤ α j r ∧ α j r ≤ α j s ∧ α j s - α j r ≤ B ∧
      sqNormField μ (fun φ x => G j s φ x - G j r φ x) ≤ ENNReal.ofReal (α j s - α j r)) →
    (∫ φ, ∑ x, ‖∑ j ∈ J, c j * d j φ x‖ ^ 2 ∂μ) ≤
      4 * B * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  classical
  intro μ α d hInc
  have hPhase (u : ℝ) (hu : 0 < u) (j : J) :=
    ou_normalized_response_phase hBridge hH mass g hg hu j.1 (A j.1 u) (Z j.1 u) (G j.1 u)
      (hResp j.1 j.2 u hu)
  choose V₁ hV₁ hP₁ using hPhase s hs
  choose V₂ hV₂ hP₂ using hPhase r hr
  let V := fun j => if hj : j ∈ J then V₁ ⟨j, hj⟩ - V₂ ⟨j, hj⟩ else 0
  have hV (j : TorusSite L) (hj : j ∈ J) : MemLp (V j) 2 μ := by
    simpa only [V, dite_eq_left hj] using (hV₁ ⟨j, hj⟩).sub (hV₂ ⟨j, hj⟩)
  have hP (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) : ∀ᵐ φ ∂μ,
      d j φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (V j) φ := by
    filter_upwards [hP₁ ⟨j, hj⟩ x, hP₂ ⟨j, hj⟩ x] with φ h₁ h₂
    dsimp only [d]
    rw [h₁, h₂]
    simp only [V, dite_eq_left hj, torusShift, Pi.sub_apply, mul_sub]
  rw [ou_sector_gradient_sq_sum (measurePreserving_torusGibbs_shift mass g) J V hV d hP,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hb, hba, hBound, hd⟩ := hInc j hj
  have hLpG (u : ℝ) (hu : 0 < u) (x : TorusSite L) : MemLp (fun φ => G j u φ x) 2 μ :=
    (hResp j hj u hu).2.1.2.1 x
  have hE := ou_response_energy_upper hExist hId mass g hg j (A j) (Z j) (G j) (hResp j hj) hr
  have hδ := ou_normalized_field_increment (G j s) (G j r) (hLpG s hs) (hLpG r hr)
    hb hba hd hE
  rw [mul_comm (4 * B)]
  exact mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hBound (by norm_num))) (sq_nonneg _)

end Phi44.Proofs
