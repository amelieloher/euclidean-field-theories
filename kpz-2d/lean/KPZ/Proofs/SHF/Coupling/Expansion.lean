module

public import KPZ.Defs.SHF.Parameters
public import KPZ.Proofs.SHF.Coupling.RadialLog
public import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.DiskProblem.Variational
import KPZ.Proofs.SHF.Coupling.LogPotential
import KPZ.Proofs.Sanity

/-!
# The coupling at the cutoff to second order (SHF paper, Lemma 5.1(i))

Source: `paper-shf/sections/05-coupling.tex:26-30` (proof of Lemma 5.1(i), `l.u`).

The paper writes `χ = 1 + v 𝒢(ρχ)` with `𝒢` the Dirichlet inverse of `-Δ` in the unit disk and
`1 ≤ χ ≤ 1 + Cv`, so `u_1 = v + v² ∫ ρ 𝒢ρ + O(v³)`, and `∫ ρ 𝒢ρ = -I_ρ/(2π)` by the Green's
function of the disk and the mean value property. Here:
* `cutoffCoupling_eq_cutoffFlux`: `u_1 = 𝔞(v)` is the flux `v ∫ ρ χ` of the radial solution
  `χ = cutoffSolution η v` of `KPZ.DiskProblem` (copied from the private
  `cutoff_signed_minimum` of `Proofs/DiskProblem.lean`);
* `abs_cutoffFlux_sub_le`: `|v ∫ ρχ - v - v² K| ≤ 2|v|³ ‖ρ̃‖²`, with
  `K = ∫ ρ(x) (𝒢ρ)(|x|) dx` (`secondCoeff`), from `χ = 1 + v 𝒢(ρ̃ χ)` on the disk
  (`neumannProfile_eq`) and `|χ - 1| ≤ 2|v| ‖ρ̃‖`;
* `secondCoeff_eq`: `K = -I_ρ/(2π)`, from `𝒢ρ(r) = -∫₀¹ sρ̃(s) log max(s, r) ds`
  (`logMaxPotential_eq_neg_radialInverse`) and the circle averages of the logarithm
  (`integral_autocorr_mul_log`). The radial Dirichlet inverse of the library replaces the
  explicit Green's function of the paper; the two agree on radial data.
-/

open MeasureTheory Set Laplacian KPZ.DiskProblem

namespace KPZ.SHF.Coupling

public noncomputable section

private theorem pairPotential_one (η : Mollifier) (v : ℝ) (x : Plane) :
    pairPotential η 1 v x = v * η.autocorr x := by
  simp only [pairPotential, rescale, one_pow, inv_one, one_smul, one_mul]

private theorem cutoffFlux_disk (η : Mollifier) (v : ℝ) :
    (∫ x, pairPotential η 1 v x * cutoffSolution η v x ∂diskVolume) = cutoffFlux η v := by
  rw [integral_pairPotential_disk η (by norm_num : (0 : ℝ) < 1) le_rfl, cutoffFlux_eq]
  simp_rw [pairPotential_one, mul_assoc]
  exact integral_const_mul _ _

/-- For `|v| ‖ρ̃‖ < 1/4`, the coupling at the cutoff is the flux of the radial solution
(after `cutoff_signed_minimum` in `Proofs/DiskProblem.lean`). -/
theorem cutoffCoupling_eq_cutoffFlux (η : Mollifier) {v : ℝ}
    (hv : ‖v‖ * ‖potentialProfile η‖ < 1 / 4) :
    cutoffCoupling η v = cutoffFlux η v := by
  have ht := norm_scaledProfileOperator_le (potentialProfile η) v
  have hhalf : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2 :=
    ht.trans (hv.le.trans (by norm_num))
  have hone : ‖scaledProfileOperator (potentialProfile η) v‖ < 1 :=
    hhalf.trans_lt (by norm_num)
  have hpos (x : Plane) (hx : ‖x‖ < 1) : 1 / 2 ≤ cutoffSolution η v x := by
    have hh := norm_cutoffSolution_sub_one_le η hhalf x hx.le
    rw [Real.norm_eq_abs, abs_le] at hh
    linarith only [hh.1, hv]
  have heq (x : Plane) (_hx : ‖x‖ < 1) :
      Δ (cutoffSolution η v) x + pairPotential η 1 v x * cutoffSolution η v x = 0 := by
    rw [pairPotential_one]
    exact laplacian_cutoffSolution η hone x
  obtain ⟨hu, -⟩ :=
    disk_minimum_of_solution η 1 v (contDiff_cutoffSolution η hone)
      (cutoffSolution_boundary η v) (by norm_num : (0 : ℝ) < 1 / 2) hpos heq
  rw [cutoffFlux_disk η v] at hu
  exact hu

/-- The second-order coefficient `K = ∫ ρ(x) (𝒢ρ)(|x|) dx = ∫ ρ 𝒢ρ`. -/
def secondCoeff (η : Mollifier) : ℝ :=
  ∫ x, η.autocorr x * radialInverse (potentialProfile η) ‖x‖

private theorem hasCompactSupport_autocorr (η : Mollifier) : HasCompactSupport η.autocorr :=
  HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (1 / 4))
    Metric.isClosed_closedBall fun x hx => η.autocorr_eq_zero_of_lt
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)

private theorem integrable_autocorr_mul (η : Mollifier) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x : Plane => η.autocorr x * f ‖x‖) :=
  ((contDiff_diskAutocorr η).continuous.mul (hf.comp continuous_norm)).integrable_of_hasCompactSupport
    ((hasCompactSupport_autocorr η).mul_right)

private theorem integrable_autocorr (η : Mollifier) : Integrable η.autocorr :=
  (contDiff_diskAutocorr η).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_autocorr η)

/-- `χ = 1 + v 𝒢ρ + v 𝒢(ρ̃(N - 1))` on the support of `ρ`. -/
private theorem autocorr_mul_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane) :
    η.autocorr x * cutoffSolution η v x =
      η.autocorr x + v * (η.autocorr x * radialInverse (potentialProfile η) ‖x‖) +
        v * (η.autocorr x * radialInverse (potentialProfile η *
          (neumannProfile (potentialProfile η) v - 1)) ‖x‖) := by
  by_cases hx : ‖x‖ ≤ 1
  · let r : Icc (0 : ℝ) 1 := ⟨‖x‖, norm_nonneg _, hx⟩
    let ρ := potentialProfile η
    let N := neumannProfile ρ v
    have hsplit : radialInverse (ρ * N) ‖x‖ =
        radialInverse ρ ‖x‖ + radialInverse (ρ * (N - 1)) ‖x‖ := by
      have h := congrArg (fun g : Profile => g r)
        (map_add radialInverseCLM ρ (ρ * (N - 1)))
      simp only [ContinuousMap.add_apply, radialInverseCLM_apply] at h
      rw [show ρ + ρ * (N - 1) = ρ * N by ring] at h
      exact h
    rw [cutoffSolution_eq_neumannProfile η hv x hx, neumannProfile_eq _ hv r]
    change η.autocorr x * (1 + v * radialInverse (ρ * N) ‖x‖) = _
    rw [hsplit]
    ring
  · rw [η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx])]
    ring

/-- **Second-order expansion of the flux**: `|v ∫ ρχ - v - v² K| ≤ 2|v|³ ‖ρ̃‖²`. -/
theorem abs_cutoffFlux_sub_le (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2) :
    |cutoffFlux η v - (v + v ^ 2 * secondCoeff η)| ≤
      2 * |v| ^ 3 * ‖potentialProfile η‖ ^ 2 := by
  have hv1 : ‖scaledProfileOperator (potentialProfile η) v‖ < 1 := hv.trans_lt (by norm_num)
  let ρ := potentialProfile η
  let g : Profile := ρ * (neumannProfile ρ v - 1)
  let E : Plane → ℝ := fun x => η.autocorr x * radialInverse g ‖x‖
  have hρ := integrable_autocorr η
  have hK := integrable_autocorr_mul η (radialInverse_contDiff ρ).continuous
  have hE : Integrable E := integrable_autocorr_mul η (radialInverse_contDiff g).continuous
  have hflux : cutoffFlux η v = v + v ^ 2 * secondCoeff η + v ^ 2 * ∫ x, E x := by
    have hA : Integrable (fun x => η.autocorr x + v * (η.autocorr x * radialInverse ρ ‖x‖)) :=
      hρ.add (hK.const_mul v)
    have h₁ : (∫ x, (η.autocorr x + v * (η.autocorr x * radialInverse ρ ‖x‖) + v * E x)) =
        (∫ x, (η.autocorr x + v * (η.autocorr x * radialInverse ρ ‖x‖))) + ∫ x, v * E x :=
      integral_add hA (hE.const_mul v)
    have h₂ : (∫ x, (η.autocorr x + v * (η.autocorr x * radialInverse ρ ‖x‖))) =
        (∫ x, η.autocorr x) + ∫ x, v * (η.autocorr x * radialInverse ρ ‖x‖) :=
      integral_add hρ (hK.const_mul v)
    rw [cutoffFlux_eq]
    simp_rw [autocorr_mul_cutoffSolution η hv1]
    change v * (∫ x, (η.autocorr x + v * (η.autocorr x * radialInverse ρ ‖x‖) + v * E x)) = _
    rw [h₁, h₂, integral_const_mul, integral_const_mul, η.integral_autocorr, secondCoeff]
    ring
  have hg : ‖g‖ ≤ ‖ρ‖ * (2 * ‖v‖ * ‖ρ‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_neumannProfile_sub_one_le ρ hv) (norm_nonneg _))
  have hEle : ‖∫ x, E x‖ ≤ ‖g‖ := by
    have hb : ∀ x, ‖E x‖ ≤ η.autocorr x * ‖g‖ := fun x => by
      by_cases hx : ‖x‖ ≤ 1
      · rw [norm_mul, Real.norm_of_nonneg (diskAutocorr_nonneg η x)]
        exact mul_le_mul_of_nonneg_left (norm_radialInverse_le g ⟨norm_nonneg _, hx⟩)
          (diskAutocorr_nonneg η x)
      · simp only [E, η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx] : 1 / 4 < ‖x‖),
          zero_mul, norm_zero, le_refl]
    refine (norm_integral_le_of_norm_le (hρ.mul_const _) (Filter.Eventually.of_forall hb)).trans_eq
      ?_
    rw [integral_mul_const, η.integral_autocorr, one_mul]
  rw [hflux, add_sub_cancel_left, abs_mul, abs_pow]
  calc
    |v| ^ 2 * |∫ x, E x| ≤ |v| ^ 2 * (‖ρ‖ * (2 * ‖v‖ * ‖ρ‖)) :=
      mul_le_mul_of_nonneg_left (hEle.trans hg) (by positivity)
    _ = 2 * |v| ^ 3 * ‖potentialProfile η‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      ring

/-- **`∫ ρ 𝒢ρ = -I_ρ/(2π)`** (`05-coupling.tex:30`). -/
theorem secondCoeff_eq (η : Mollifier) :
    secondCoeff η = -(interactionLog η / (2 * Real.pi)) := by
  have hne : ∀ᵐ x : Plane, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (0 : Plane)
  have hI : interactionLog η =
      ∫ x, -(2 * Real.pi) * (η.autocorr x * radialInverse (potentialProfile η) ‖x‖) := by
    unfold interactionLog
    refine integral_congr_ae (hne.mono fun x hx => ?_)
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    by_cases hx₁ : ‖x‖ ≤ 1
    · rw [integral_autocorr_mul_log η hx₁,
        logMaxPotential_eq_neg_radialInverse η (norm_pos_iff.mpr hx) hx₁]
      ring
    · rw [η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx₁])]
      ring
  rw [hI, integral_const_mul, secondCoeff]
  field_simp

end

end KPZ.SHF.Coupling
