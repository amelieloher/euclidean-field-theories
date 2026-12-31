module

public import Phi44.Proofs.S1011.Cov.Directions
public import Phi44.Proofs.S1011.Cov.ScaledSlice
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The two line amplitudes in the Fourier decomposition at paper line
3223, with their quantitative derivative bounds. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set
open scoped ContDiff

/-- Apply the scale-uniform Poisson estimate both to the subtracted
interacting amplitude and to the reciprocal lattice dispersion. -/
public theorem covariance_position_line {c H S₀ : ℝ} (hc : 0 < c) (hH : 0 < H) (hS : 0 < S₀) :
    ∃ B > (0 : ℝ), ∀ {l : ℝ}, 0 < l → l ≤ 1 →
      ∀ (j : Fin 4) (q : Fin 3 → ℝ) (Θ : Measure ℝ) [IsFiniteMeasure Θ],
      Θ (Ioo (-1 : ℝ) 1)ᶜ = 0 → (j = 0 → Θ (Iio 0) = 0) →
      ∀ {G : ℝ → ℝ}, (∀ᵐ t : ℝ, G t = ∫ w, poissonSliceKernel w t ∂Θ) →
      ∀ {ν E t₀ : ℝ}, (3 / 4 : ℝ) ≤ ν → ν ≤ 5 / 4 → 0 ≤ E →
      c * l ^ 2 ≤ covariance_realSliceOmega t₀ →
      (j ≠ 0 → c * l ^ 2 ≤ 4 - covariance_realSliceOmega t₀) →
      |Real.sin t₀| ≤ H * l →
      let disp (t : ℝ) := latticeSymbol (covariance_directionCoordinates j (q, t))
      c * l ^ 2 ≤ disp t₀ →
      (∀ t, |t - t₀| < S₀ * l → c * l ^ 2 ≤ disp t ∧ disp t ≤ H ^ 2 * l ^ 2) →
      (∀ᵐ t : ℝ, |t - t₀| < S₀ * l → |disp t * G t - ν⁻¹| ≤ E) →
      let F (t : ℝ) : ℂ := ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (ν * disp t)⁻¹ : ℝ)
      let V (t : ℝ) : ℂ := ((disp t)⁻¹ : ℝ)
      (ContDiffAt ℝ ∞ F t₀ ∧ ∀ n : ℕ, n ≤ 3 →
        ‖iteratedDeriv n F t₀‖ ≤ B * E / l ^ (2 + n)) ∧
      (ContDiffAt ℝ ∞ V t₀ ∧ ∀ n : ℕ, n ≤ 3 →
        ‖iteratedDeriv n V t₀‖ ≤ B / l ^ (2 + n)) := by
  obtain ⟨B, hB, h⟩ := covariance_scaled_slice (half_pos hc) hH.le hS
  let L := B * (2 * H ^ 2 + 1)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro l hl hl₁ j q Θ hΘfin hΘ hΘr G hG ν E t₀ hν hν₁ hE hsep hsep' hsin disp hω₀ hω htest F V
  let : IsFiniteMeasure Θ := hΘfin
  obtain ⟨β, hβ, hβeq⟩ := covariance_direction_dispersion j q
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hν
  have hνsq : ν ^ 2 ≤ 2 := (pow_le_pow_left₀ hν₀.le hν₁ 2).trans (by norm_num)
  have hsep₁ : c / 2 * l ^ 2 ≤ covariance_realSliceOmega t₀ :=
    (mul_le_mul_of_nonneg_right (half_le_self hc.le) (sq_nonneg _)).trans hsep
  have hsep₂ (hn : j ≠ 0) : c / 2 * l ^ 2 ≤ 4 - covariance_realSliceOmega t₀ :=
    (mul_le_mul_of_nonneg_right (half_le_self hc.le) (sq_nonneg _)).trans (hsep' hn)
  have hW (t : ℝ) :
      ν * disp t = ν * disp t₀ + (ν * β) * (covariance_realSliceOmega t - covariance_realSliceOmega t₀) := by
    change ν * latticeSymbol (covariance_directionCoordinates j (q, t)) = _
    rw [hβeq t t₀]
    ring
  have hβ' : |ν * β| ≤ 3 := by
    rw [abs_mul, abs_of_pos hν₀]
    exact (mul_le_mul hν₁ hβ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ha : c / 2 * l ^ 2 ≤ ν * disp t₀ := by
    have hωpos : 0 ≤ disp t₀ := (by positivity : 0 ≤ c * l ^ 2).trans hω₀
    have hh' := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ ν by linarith only [hν]) hωpos
    exact (by linarith only [mul_le_mul_of_nonneg_left hω₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num)] :
      c / 2 * l ^ 2 ≤ (1 / 2) * disp t₀).trans (by simpa only [one_div] using hh')
  have hM : 0 ≤ 2 * H ^ 2 * E := by positivity
  have htest' : ∀ᵐ t : ℝ, |t - t₀| < S₀ * l →
      |(ν * disp t) ^ 2 * G t - ν * disp t| ≤ (2 * H ^ 2 * E) * l ^ 2 := by
    filter_upwards [htest] with t ht ht₀
    have hωt := hω t ht₀
    have hωpos : 0 ≤ disp t := (by positivity : 0 ≤ c * l ^ 2).trans hωt.1
    have he : (ν * disp t) ^ 2 * G t - ν * disp t =
        (ν ^ 2 * disp t) * (disp t * G t - ν⁻¹) := by field_simp [hν₀.ne']
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hωpos)]
    calc
      _ ≤ (2 * (H ^ 2 * l ^ 2)) * E :=
        mul_le_mul (mul_le_mul hνsq hωt.2 hωpos (by norm_num)) (ht ht₀) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hte := h hl hl₁ Θ hΘ hΘr hG ha hβ' hM hsep₁ hsep₂ hsin (by
    simp_rw [← hW]
    exact htest')
  have hFE : (fun t : ℝ => ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) -
        (ν * disp t₀ + ν * β * (covariance_realSliceOmega t - covariance_realSliceOmega t₀))⁻¹ : ℝ) : ℝ → ℂ) = F := by
    funext t
    rw [← hW]
  dsimp only at hte
  rw [hFE] at hte
  refine ⟨⟨hte.1, ?_⟩, ?_⟩
  · intro n hn
    refine (hte.2 n hn).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    dsimp only [L]
    nlinarith only [mul_nonneg hB.le hE]
  have hωE (t : ℝ) : disp t = disp t₀ + β * (covariance_realSliceOmega t - covariance_realSliceOmega t₀) :=
    hβeq t t₀
  have hzero : ∀ᵐ t : ℝ, (0 : ℝ) = ∫ w, poissonSliceKernel w t ∂(0 : Measure ℝ) :=
    Eventually.of_forall fun _ => (integral_zero_measure _).symm
  have htestZero : ∀ᵐ t : ℝ, |t - t₀| < S₀ * l →
      |disp t ^ 2 * (0 : ℝ) - disp t| ≤ H ^ 2 * l ^ 2 := by
    refine Eventually.of_forall fun t ht => ?_
    have hωt := hω t ht
    simpa only [mul_zero, zero_sub, abs_neg, abs_of_nonneg ((by positivity : 0 ≤ c * l ^ 2).trans hωt.1)]
      using hωt.2
  have ha₀ : c / 2 * l ^ 2 ≤ disp t₀ :=
    (mul_le_mul_of_nonneg_right (half_le_self hc.le) (sq_nonneg _)).trans hω₀
  have hfree := h hl hl₁ (0 : Measure ℝ) (by simp) (by simp)
    hzero ha₀ (hβ.trans (by norm_num)) (sq_nonneg H) hsep₁ hsep₂ hsin (by
      simp_rw [← hωE]
      exact htestZero)
  have hneg : (fun t : ℝ => ((∫ w, poissonSliceKernel w t ∂(0 : Measure ℝ) : ℝ) -
        (disp t₀ + β * (covariance_realSliceOmega t - covariance_realSliceOmega t₀))⁻¹ : ℝ) : ℝ → ℂ) =
        fun t => -V t := by
    funext t
    rw [← hωE, integral_zero_measure, zero_sub, ofReal_neg]
  dsimp only at hfree
  rw [hneg] at hfree
  have hV : ContDiffAt ℝ ∞ V t₀ := by simpa only [neg_neg] using hfree.1.neg
  refine ⟨hV, fun n hn => ?_⟩
  have hh := hfree.2 n hn
  rw [iteratedDeriv_fun_neg, norm_neg] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by dsimp only [L]; nlinarith only [hB, mul_nonneg hB.le (sq_nonneg H)])
    (by positivity))

end Phi44.Proofs
