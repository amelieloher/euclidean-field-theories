module

public import SigmaModel.Defs.Point.Correlation

/-! Stiffness and diffusion length comparisons for the halving argument, L7744–L7764. -/

public section

namespace SigmaModel.PointEarlyWeightTools

open Real

/-- Shortening a length by a bounded factor changes the remaining stiffness by at most
the logarithmic gap times the dimension factor. -/
theorem remaining_shorten {n : ℕ} (hn : 3 ≤ n) {β r B r' : ℝ}
    (h : IsRemaining n β r B) (hB : 1 ≤ B) (hr' : 1 ≤ r') (hle : r' ≤ r) :
    ∃ B', IsRemaining n β r' B' ∧ B ≤ B' ∧
      B' ≤ B + ((n : ℝ) - 2) * log (r / r') := by
  have hmono := logLength_strictMonoOn hn
  have hgap : logLength n B ≤ logLength n β - log r' := by
    rw [h.2.2.2]
    linarith [log_le_log (by linarith : 0 < r') hle]
  obtain ⟨B', h'⟩ := exists_isRemaining hn hr' h.2.1
    ((hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) h.2.2.1 h.2.2.1).trans hgap)
  have hBB' : B ≤ B' := (hmono.le_iff_le h.2.2.1 h'.2.2.1).mp (hgap.trans_eq h'.2.2.2.symm)
  refine ⟨B', h', hBB', ?_⟩
  have hBp : 0 < B := by linarith
  have hB'p : 0 < B' := hBp.trans_le hBB'
  have hlog := log_le_sub_one_of_pos (div_pos hB'p hBp)
  rw [log_div hB'p.ne' hBp.ne'] at hlog
  have hdiv : B' / B - 1 ≤ B' - B := by
    rw [div_sub_one hBp.ne']
    apply (div_le_iff₀ hBp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hBB') (sub_nonneg.mpr hB)]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have he : logLength n B' - logLength n B = log (r / r') := by
    rw [h'.2.2.2, h.2.2.2, log_div (by linarith [h.1]) (by linarith)]
    ring
  have he' := congrArg (fun z : ℝ => z * ((n : ℝ) - 2)) he
  simp only [logLength, sub_mul, div_mul_cancel₀ _ hd.ne'] at he'
  have hp := mul_le_mul_of_nonneg_right pi_gt_three.le (sub_nonneg.mpr hBB')
  nlinarith only [he', hlog, hdiv, hp, sub_nonneg.mpr hBB']

/-- For a shortening by at most two the stiffness ratio is uniformly bounded. -/
theorem remaining_shorten_two {n : ℕ} (hn : 3 ≤ n) {β r B r' : ℝ}
    (h : IsRemaining n β r B) (hB : 1 ≤ B) (hr' : 1 ≤ r') (hle : r' ≤ r)
    (hnear : r ≤ 2 * r') :
    ∃ B', IsRemaining n β r' B' ∧ B ≤ B' ∧ B' ≤ (n : ℝ) * B := by
  obtain ⟨B', h', hBB', hdiff⟩ := remaining_shorten hn h hB hr' hle
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : log (r / r') ≤ 1 := by
    have hp : 0 < r / r' := div_pos (by linarith [h.1]) (by linarith)
    have hh : r / r' ≤ 2 := (div_le_iff₀ (by linarith : 0 < r')).mpr (by linarith)
    linarith [log_le_sub_one_of_pos hp]
  refine ⟨B', h', hBB', hdiff.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) - 2 by linarith),
    mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (sub_nonneg.mpr hB)]

theorem exponent_sub_one_nonneg {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l) :
    0 ≤ harmonicExponent n l - 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hd : 0 < (n : ℝ) - 2 := by linarith
  unfold harmonicExponent
  apply sub_nonneg.mpr
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ (l : ℝ) + n - 2 by linarith)]

theorem gradientScale_sq {n l : ℕ} {β r B : ℝ}
    (hβ : 0 < β) (hB : 0 < B) :
    pointGradientScale n l β r B ^ 2 = (B / β) ^ (harmonicExponent n l - 1) / r ^ 2 := by
  unfold pointGradientScale
  rw [div_pow, ← rpow_natCast, ← rpow_mul (div_nonneg hB.le hβ.le)]
  congr 2
  ring

theorem diffusion_length_ge_one (β s : ℝ) : 1 ≤ pointLength β s := le_max_left _ _

theorem diffusion_length_sq {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    β * s ≤ pointLength β s ^ 2 := by
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right 1 (sqrt (β * s))) 2
  rwa [sq_sqrt (mul_nonneg hβ hs)] at hh

theorem diffusion_length_large {β s : ℝ} (h : 1 ≤ β * s) :
    pointLength β s = sqrt (β * s) := by
  unfold pointLength
  rw [max_eq_right (by simpa using sqrt_le_sqrt h)]

theorem diffusion_length_half {β s : ℝ} (h : 2 < β * s) :
    pointLength β s = sqrt 2 * pointLength β (s / 2) := by
  have h' : 1 ≤ β * (s / 2) := by linarith only [h]
  rw [diffusion_length_large (by linarith : 1 ≤ β * s), diffusion_length_large h',
    ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Squared gradient scale ratio over lengths within a factor two. -/
theorem gradientScale_ratio {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    {β r B r' B' : ℝ} (hβ : 0 < β) (hB : 0 < B) (hBB' : B ≤ B')
    (hr' : 0 < r') (hr : 0 < r) (hle : r ≤ 2 * r') (hnear : B' ≤ (n : ℝ) * B) :
    pointGradientScale n l β r' B' ^ 2 ≤
      (4 * (n : ℝ) ^ (harmonicExponent n l - 1)) * pointGradientScale n l β r B ^ 2 := by
  have hB' := hB.trans_le hBB'
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hp := exponent_sub_one_nonneg hn hl
  rw [gradientScale_sq hβ hB, gradientScale_sq hβ hB']
  have hnum : (B' / β) ^ (harmonicExponent n l - 1) ≤
      (n : ℝ) ^ (harmonicExponent n l - 1) * (B / β) ^ (harmonicExponent n l - 1) := by
    rw [← mul_rpow hn' (div_nonneg hB.le hβ.le)]
    apply rpow_le_rpow (div_nonneg hB'.le hβ.le) _ hp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnear hβ.le
  have hden : r ^ 2 ≤ 4 * r' ^ 2 := by
    nlinarith [pow_le_pow_left₀ hr.le hle 2]
  calc
    _ ≤ ((n : ℝ) ^ (harmonicExponent n l - 1) * (B / β) ^ (harmonicExponent n l - 1)) /
        r' ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ _ := by
      calc
        _ ≤ (4 * ((n : ℝ) ^ (harmonicExponent n l - 1) *
            (B / β) ^ (harmonicExponent n l - 1))) / r ^ 2 := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hr') (sq_pos_of_pos hr)).mpr
          calc
            _ ≤ ((n : ℝ) ^ (harmonicExponent n l - 1) *
                (B / β) ^ (harmonicExponent n l - 1)) * (4 * r' ^ 2) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
            _ = _ := by ring
        _ = _ := by ring

/-- At small times the normalized gradient scale has a uniform lower bound. -/
theorem gradientScale_small {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    {β r B : ℝ} (h : IsRemaining n β r B) (hB : 1 ≤ B) (hr : r ≤ 2) :
    1 ≤ (4 * (n : ℝ) ^ (harmonicExponent n l - 1)) *
      pointGradientScale n l β r B ^ 2 := by
  obtain ⟨B', h', hBB', hnear⟩ := remaining_shorten_two hn h hB (by norm_num : (1 : ℝ) ≤ 1)
    h.1 (by simpa using hr)
  have he : B' = β := isRemaining_unique hn h'
    ⟨le_rfl, h.2.1, h.2.1, by simp⟩
  subst B'
  have hβ : 0 < β := by linarith
  have hh := gradientScale_ratio hn hl hβ (by linarith : 0 < B) hBB' one_pos
    (by linarith [h.1] : 0 < r) (by simpa using hr) hnear
  simpa [pointGradientScale, hβ.ne'] using hh

theorem diffusion_time_eq {β s : ℝ} (hβ : 0 < β) (h : 1 ≤ β * s) :
    pointTime β (pointLength β s) = s := by
  rw [pointTime, diffusion_length_large h, sq_sqrt (by linarith : 0 ≤ β * s)]
  field_simp

theorem heat_energy_scale {n l : ℕ} {β r B : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hr : 0 < r) (C U : ℝ)
    (h : pointTime β r * U ≤ C / B * (B / β) ^ harmonicExponent n l) :
    U ≤ C * pointGradientScale n l β r B ^ 2 := by
  have hb := div_pos hB hβ
  rw [gradientScale_sq hβ hB]
  rw [show harmonicExponent n l = (harmonicExponent n l - 1) + 1 by ring,
    rpow_add hb, rpow_one] at h
  unfold pointTime at h
  have he : C / B * ((B / β) ^ (harmonicExponent n l - 1) * (B / β)) =
      (C * (B / β) ^ (harmonicExponent n l - 1)) / β := by
    field_simp
  rw [he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ] at h
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hr)]
  simpa only [mul_comm] using h

end SigmaModel.PointEarlyWeightTools
