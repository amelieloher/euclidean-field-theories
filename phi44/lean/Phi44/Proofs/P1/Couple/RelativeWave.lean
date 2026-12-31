module

public import Phi44.Proofs.P1.Couple.ScoreTranslation
public import Phi44.Proofs.P1.Couple.RelativeDomain
public import Phi44.Proofs.P1.Couple.ScoreBound
import Phi44.Proofs.P1.Couple.RelativeScore
import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.P1.Couple.ExportsWaveGeneratorLocal

/-! From the projected generator to the force on a covariance-relative
wave, as in paper lines 3314–3318. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal ContDiff

private theorem sqNorm_eq_ofReal_integral {N : ℕ} {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : MemLp F 2 μ) :
    sqNorm μ F = ENNReal.ofReal (∫ z, ‖F z‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hF.norm.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), sqNorm]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem eLpNorm_sq {N : ℕ} {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : MemLp F 2 μ) :
    eLpNorm F 2 μ ^ (2 : ℝ) = sqNorm μ F := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, sqNorm, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- The generator on a normalized wave is square integrable when each
coordinate force is square integrable, by its explicit finite sum. -/
public theorem coupling_wave_generator_memLp {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) (j : TorusSite N) :
    MemLp (generator H (wave j)) 2 (gibbsLaw H) := by
  have hh : generator H (wave j) = fun φ => -∑ i, (sitePartial i H φ : ℂ) * waveCoeff j i :=
    funext (CoupleLocal.exports_generator_wave H j)
  rw [hh]
  have hh' (i : TorusSite N) :
      MemLp (fun φ => (sitePartial i H φ : ℂ) * waveCoeff j i) 2 (gibbsLaw H) := by
    rw [show (fun φ : TorusField N => (sitePartial i H φ : ℂ) * waveCoeff j i) =
      fun φ => waveCoeff j i * (sitePartial i H φ : ℂ) from funext fun _ => mul_comm _ _]
    exact (hH i).ofReal.const_mul (waveCoeff j i)
  exact (memLp_finsetSum Finset.univ fun i _ => hh' i).neg

/-- The projected-generator bound at every wave gives the force bound in
every direction. The eigenvalue is the actual wave variance. -/
public theorem coupling_relative_score_from_generator {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (hD : HasGibbsDensity H)
    (hSym : ∀ a : TorusSite N, ∀ φ : TorusField N, H (φ ∘ Equiv.addRight a) = H φ)
    (hField : ∀ i, MemLp (fun φ : TorusField N => φ i) 2 (gibbsLaw H))
    (hForce : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H))
    (hC : (covariance_secondMoments (gibbsLaw H)).PosDef)
    (hEig : ∀ j : TorusSite N,
      covariance_complexMatrix (covariance_secondMoments (gibbsLaw H)) *ᵥ covariance_planeWave j =
        ((∫ φ, ‖wave j φ‖ ^ 2 ∂gibbsLaw H : ℝ) : ℂ) • covariance_planeWave j)
    (hWave : ∀ j : TorusSite N, MemLp (wave j) 2 (gibbsLaw H) ∧ 0 < sqNorm (gibbsLaw H) (wave j))
    {K : ℝ} (hK : 0 ≤ K)
    (hGen : ∀ j, sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) (generator H (wave j))) ≤
      ENNReal.ofReal (K ^ 2)) :
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ ((covariance_secondMoments (gibbsLaw H))⁻¹ *ᵥ φ))
    (∀ i, MemLp (sitePartial i V) 2 (gibbsLaw H)) ∧
      ∀ u : TorusField N, ∑ x, u x ^ 2 = 1 →
        (∫⁻ φ, ENNReal.ofReal ((∑ x, u x * sitePartial x V φ) ^ 2) ∂gibbsLaw H) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal K := by
  intro V
  let μ := gibbsLaw H
  let C := covariance_secondMoments μ
  have hP : (C⁻¹)ᵀ = C⁻¹ := hC.inv.isHermitian.isSymm.eq
  obtain ⟨hV, hVF⟩ := coupling_relative_regular C⁻¹ hP hH μ hField hForce
  refine ⟨hVF, coupling_relative_directional_score hH.continuous.measurable hSym hK hV hVF fun j => ?_⟩
  let G := ∫ φ, ‖wave j φ‖ ^ 2 ∂μ
  have hG : 0 < G := by
    have hh := (hWave j).2
    rw [sqNorm_eq_ofReal_integral (hWave j).1, ENNReal.ofReal_pos] at hh
    exact hh
  have hNorm : (sqNorm μ (wave j)).toReal = G := by
    rw [sqNorm_eq_ofReal_integral (hWave j).1, ENNReal.toReal_ofReal hG.le]
  have hi (x : TorusSite N) :
      ∑ i, (C⁻¹ x i : ℂ) * waveCoeff j i = ((((sqNorm μ (wave j)).toReal : ℝ) : ℂ)⁻¹) *
        waveCoeff j x := by
    have hw (i : TorusSite N) : waveCoeff j i = ((N : ℂ) ^ 2)⁻¹ * covariance_planeWave j i := rfl
    simp only [hNorm, ← Complex.ofReal_inv, hw, mul_left_comm _ (((N : ℂ) ^ 2)⁻¹), ← Finset.mul_sum]
    exact congrArg (((N : ℂ) ^ 2)⁻¹ * ·)
      (inv_formWave C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
        (covariance_planeWave j) G hG.ne' (fun y => congrFun (hEig j) y) x)
  let F := perpPart μ (wave j) (generator H (wave j))
  have hF : MemLp F 2 μ := (coupling_wave_generator_memLp hForce j).sub ((hWave j).1.const_mul _)
  have he (φ : TorusField N) : wave j (fun x => sitePartial x V φ) = -F φ :=
    coupling_wave_relative_score j C⁻¹ hP (hH.differentiable (by simp)) hD hField hForce hi φ
  have h := hGen j
  change sqNorm μ F ≤ _ at h
  rw [sqNorm_eq_ofReal_integral hF] at h
  change (∫ φ, ‖wave j (fun x => sitePartial x V φ)‖ ^ 2 ∂μ) ≤ K ^ 2
  simp only [he, norm_neg]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg K)).mp h

/-- Combine the two pieces of (S4) at a flow level. -/
public theorem coupling_level_projected_generator {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} (j : TorusSite N) {W : TorusField N → ℂ}
    (hY : MemLp (wave j) 2 (gibbsLaw H))
    (hForce : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) (hW : MemLp W 2 (gibbsLaw H))
    {C γ ν : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hMix : sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j)
      (fun φ => generator H (wave j) φ + (↑(ν ^ 2 * γ) : ℂ) * W φ)) ≤
      ENNReal.ofReal ((C * γ ^ 2) ^ 2))
    (hWick : sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) W) ≤ ENNReal.ofReal (C ^ 2)) :
    sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) (generator H (wave j))) ≤
      ENNReal.ofReal ((5 * C * γ) ^ 2) := by
  let μ := gibbsLaw H
  let F := generator H (wave j)
  let Y := wave j
  have hf := coupling_wave_generator_memLp hForce j
  have h := coupling_projected_score_bound hY hf hW ((ν ^ 2 * γ : ℝ) : ℂ)
    (mul_nonneg hC (sq_nonneg _)) hC hMix hWick
  have hreal : (C * γ ^ 2 + ν ^ 2 * γ * C) ≤ 5 * C * γ := by
    have ha : γ ^ 2 ≤ γ := by nlinarith only [mul_nonneg hγ (sub_nonneg.mpr hγ₁)]
    have hb : ν ^ 2 ≤ 4 := by
      exact (pow_le_pow_left₀ (by linarith [hν.1]) hν.2 2).trans_eq (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left ha hC, mul_le_mul_of_nonneg_right hb (mul_nonneg hγ hC)]
  have he : ‖((ν ^ 2 * γ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (ν ^ 2 * γ) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [he, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have h' := h.trans (ENNReal.ofReal_le_ofReal hreal)
  have h'' := ENNReal.rpow_le_rpow h' (by norm_num : (0 : ℝ) ≤ 2)
  have hF : MemLp (perpPart μ Y F) 2 μ := hf.sub (hY.const_mul _)
  rw [eLpNorm_sq hF, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)] at h''
  exact h''

end Phi44.Proofs
