module

public import Phi44.Proofs.S1011.Cov.LocalSlice

/-! Scale-uniform form of the line derivative bounds in paper line 3210. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped ContDiff

/-- With dispersion of order λ² and sine of order λ, the first three line
derivatives of the Poisson error cost one inverse power of λ per derivative. -/
public theorem covariance_scaled_slice {c H S₀ : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hS : 0 < S₀) :
    ∃ B > (0 : ℝ), ∀ {l : ℝ}, 0 < l → l ≤ 1 →
      ∀ (Θ : Measure ℝ) [IsFiniteMeasure Θ], ∀ {onRight : Prop},
      Θ (Ioo (-1 : ℝ) 1)ᶜ = 0 → (onRight → Θ (Iio 0) = 0) →
      ∀ {G : ℝ → ℝ}, (∀ᵐ t : ℝ, G t = ∫ w, poissonSliceKernel w t ∂Θ) →
      ∀ {a β M t₀ : ℝ}, c * l ^ 2 ≤ a → |β| ≤ 3 → 0 ≤ M →
      c * l ^ 2 ≤ covariance_realSliceOmega t₀ →
      (¬onRight → c * l ^ 2 ≤ 4 - covariance_realSliceOmega t₀) →
      |Real.sin t₀| ≤ H * l →
      let Ω (t : ℝ) := a + β * (covariance_realSliceOmega t - covariance_realSliceOmega t₀)
      (∀ᵐ t : ℝ, |t - t₀| < S₀ * l → |Ω t ^ 2 * G t - Ω t| ≤ M * l ^ 2) →
      let F (t : ℝ) : ℂ := ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (Ω t)⁻¹ : ℝ)
      ContDiffAt ℝ ∞ F t₀ ∧ ∀ n : ℕ, n ≤ 3 →
        ‖iteratedDeriv n F t₀‖ ≤ B * M / l ^ (2 + n) := by
  let ρ₀ := min (c / 40) (S₀ ^ 2 / (Real.pi ^ 2 + 1))
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  have hcρ : ρ₀ ≤ c / 40 := min_le_left _ _
  have hsρ : ρ₀ ≤ S₀ ^ 2 / (Real.pi ^ 2 + 1) := min_le_right _ _
  let R₀ := min 1 (ρ₀ / (4 * (H + 1)))
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (by positivity)
  have hR₁ : R₀ ≤ 1 := min_le_left _ _
  have hRρ : 4 * (H + 1) * R₀ ≤ ρ₀ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (H + 1))).mp (min_le_right 1 (ρ₀ / (4 * (H + 1))))
    rwa [mul_comm] at hh
  let B := (6 * 404 : ℝ) / (c ^ 2 * R₀ ^ 3)
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro l hl hl₁ Θ hΘfin onRight hΘ hΘr G hG a β M t₀ ha hβ hM hsep hsep' hsin Ω htest F
  let : IsFiniteMeasure Θ := hΘfin
  let ρ := ρ₀ * l ^ 2
  let R := R₀ * l
  let b := β * ρ
  have ha₀ : 0 < a := (mul_pos hc (sq_pos_of_pos hl)).trans_le ha
  have hρ : 0 < ρ := mul_pos hρ₀ (sq_pos_of_pos hl)
  have hR : 0 < R := mul_pos hR₀ hl
  have hRle : R ≤ l := mul_le_of_le_one_left hl.le hR₁
  have hρle : 40 * ρ ≤ c * l ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hcρ (sq_nonneg l)
    dsimp only [ρ]
    linarith only [hh]
  have hb : |b| ≤ a / 2 := by
    dsimp only [b]
    rw [abs_mul, abs_of_pos hρ]
    have hprod := mul_le_mul_of_nonneg_right hβ hρ.le
    linarith only [hprod, hρle, ha, hρ]
  have hsep₁ : 20 * ρ ≤ covariance_realSliceOmega t₀ := by linarith only [hρle, hsep, hρ]
  have hsep₂ (hn : ¬onRight) : 20 * ρ ≤ 4 - covariance_realSliceOmega t₀ := by
    linarith only [hρle, hsep' hn, hρ]
  have hmap : 2 * R * (|Real.sin t₀| + R) ≤ ρ / 2 := by
    calc
      _ ≤ 2 * R * (H * l + l) :=
        mul_le_mul_of_nonneg_left (add_le_add hsin hRle) (by positivity)
      _ = (4 * (H + 1) * R₀) * l ^ 2 / 2 := by dsimp only [R]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRρ (sq_nonneg l)) (by norm_num)
  have hsample : Real.pi ^ 2 / 4 * ρ < (S₀ * l) ^ 2 := by
    have hh : Real.pi ^ 2 / 4 * ρ₀ < S₀ ^ 2 := by
      have hh := (le_div_iff₀ (by positivity : 0 < Real.pi ^ 2 + 1)).mp hsρ
      have hlt : Real.pi ^ 2 / 4 < Real.pi ^ 2 + 1 := by linarith only [sq_nonneg Real.pi]
      exact (mul_lt_mul_of_pos_right hlt hρ₀).trans_le (by simpa only [mul_comm] using hh)
    dsimp only [ρ]
    rw [mul_pow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hh (sq_pos_of_pos hl)
  let W (t : ℝ) := a + b * ((covariance_realSliceOmega t - covariance_realSliceOmega t₀) / ρ)
  have hW (t : ℝ) : W t = Ω t := by
    dsimp only [W, Ω, b]
    rw [mul_assoc, mul_div_cancel₀ _ hρ.ne']
  have htest' : ∀ᵐ t : ℝ, |t - t₀| < S₀ * l → |W t ^ 2 * G t - W t| ≤ M * l ^ 2 := by
    simpa only [hW] using htest
  have hsl := covariance_local_slice Θ hΘ hΘr hG ha₀ hb hρ hR (hRle.trans hl₁) (mul_pos hS hl)
    hsep₁ hsep₂ hmap hsample htest'
  have hEq : (fun t : ℝ => ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) -
        (a + b * ((covariance_realSliceOmega t - covariance_realSliceOmega t₀) / ρ))⁻¹ : ℝ) : ℝ → ℂ) = F := by
    funext t
    change (((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (W t)⁻¹ : ℝ) : ℂ) =
      (((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (Ω t)⁻¹ : ℝ) : ℂ)
    rw [hW]
  dsimp only at hsl
  rw [hEq] at hsl
  refine ⟨hsl.1, fun n hn => (hsl.2 n).trans ?_⟩
  have hfact : (n.factorial : ℝ) ≤ 6 := by interval_cases n <;> norm_num
  have hpow : R₀ ^ 3 ≤ R₀ ^ n := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hR₀.le hR₁)
  have hden : (c * l ^ 2) ^ 2 * (R₀ ^ 3 * l ^ n) ≤ a ^ 2 * R ^ n := by
    have hpa := pow_le_pow_left₀ (by positivity : 0 ≤ c * l ^ 2) ha 2
    have hpb : R₀ ^ 3 * l ^ n ≤ R ^ n := by
      rw [show R = R₀ * l from rfl, mul_pow]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    exact mul_le_mul hpa hpb (by positivity) (sq_nonneg _)
  rw [← mul_div_assoc, div_div]
  calc
    _ ≤ (6 * (404 * (M * l ^ 2))) / ((c * l ^ 2) ^ 2 * (R₀ ^ 3 * l ^ n)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfact (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = _ := by
      dsimp only [B]
      rw [pow_add]
      field_simp [hc.ne', hl.ne', hR₀.ne']

end Phi44.Proofs
