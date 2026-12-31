module

public import SigmaModel.Statements.Spin.Prediction
public import SigmaModel.Proofs.Drift.Product.Product

/-!
# Scales for harmonic prediction
L3533 and L3542–L3548. Spacing of the remaining strengths,
bounded increments, and propagation of the margin to earlier levels.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Real

theorem remaining_anti {n L i j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ j) y) (hij : i ≤ j) : y ≤ x := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply ((logLength_strictMonoOn hn).le_iff_le hj.2.2.1 hi.2.2.1).mp
  rw [hi.2.2.2, hj.2.2.2, log_pow, log_pow]
  linarith only [mul_le_mul_of_nonneg_right hij' (log_nonneg (by linarith : 1 ≤ (L : ℝ)))]

theorem gamma_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) : 0 < stiffGamma n L := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  exact div_pos (mul_pos (by linarith) (log_pos (by linarith))) (by positivity)

theorem remaining_spacing {n L i j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ j) y) (hij : i ≤ j) (hy : 1 ≤ y) :
    stiffGamma n L * (j - i : ℕ) ≤ x - y ∧
      x - y ≤ 2 * stiffGamma n L * (j - i : ℕ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hp : 0 < 2 * π := by positivity
  have hΦ : logLength n x - logLength n y = ((j : ℝ) - i) * log L := by
    rw [hi.2.2.2, hj.2.2.2, log_pow, log_pow]
    ring
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff hd.ne'] at hΦ
  have hs : x - y = stiffGamma n L * (j - i : ℕ) + (log x - log y) / (2 * π) := by
    rw [Nat.cast_sub hij, stiffGamma, div_mul_eq_mul_div, ← add_div, eq_div_iff hp.ne']
    nlinarith only [hΦ]
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hyx := remaining_anti hn hL hi hj hij
  have hlog₀ := sub_nonneg.mpr (log_le_log hy₀ hyx)
  have hlog := log_le_sub_one_of_pos (div_pos (hy₀.trans_le hyx) hy₀)
  rw [log_div (hy₀.trans_le hyx).ne' hy₀.ne', ← div_self hy₀.ne', ← sub_div] at hlog
  have hlog' := hlog.trans (div_le_self (sub_nonneg.mpr hyx) hy)
  have hp' : 2 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨?_, ?_⟩
  · linarith only [hs, div_nonneg hlog₀ hp.le]
  · have := (div_le_div_of_nonneg_right hlog' hp.le).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) (by norm_num) hp')
    linarith only [hs, this]

theorem noise_sq {b : ℝ} (hb : 0 < b) : spinNoise b ^ 2 = b⁻¹ := by
  rw [spinNoise, inv_pow, Real.sq_sqrt hb.le]

theorem noise_pos {b : ℝ} (hb : 0 < b) : 0 < spinNoise b :=
  inv_pos.mpr (Real.sqrt_pos.mpr hb)

theorem noise_ratio {b b' K : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (_hK : 0 ≤ K) (hlarge : 10 * K ≤ b) (hd : |b' - b| ≤ K) :
    (9 / 10 : ℝ) * spinNoise b ≤ spinNoise b' ∧ spinNoise b' ≤ 2 * spinNoise b := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  have h1 : b' ≤ (100 / 81 : ℝ) * b := by linarith
  have h2 : b ≤ 4 * b' := by linarith
  have hg := noise_pos hb
  have hg' := noise_pos hb'
  have hh1 : (81 / 100 : ℝ) * b' ≤ b := by linarith
  have hh3 : (81 / 100 : ℝ) * b⁻¹ ≤ b'⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ hb hb').2 (by linarith only [hh1])
  constructor
  · apply (sq_le_sq₀ (by positivity) hg'.le).mp
    rw [mul_pow, noise_sq hb, noise_sq hb']
    norm_num
    exact hh3
  · apply (sq_le_sq₀ hg'.le (by positivity)).mp
    rw [mul_pow, noise_sq hb, noise_sq hb']
    norm_num
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ hb' hb).2 (by linarith only [h2])

theorem log_comparison {b B M₀ : ℝ} (hM : 0 ≤ M₀)
    (hB : 2 * M₀ + 4 ≤ B) (h : |b - B| ≤ M₀) :
    1 < b ∧ 1 < B ∧ b / 2 ≤ B ∧ B / 2 ≤ b ∧
      1 + Real.log b / 2 ≤ 1 + Real.log B ∧
      1 + Real.log B ≤ 2 * (1 + Real.log b) ∧
      1 + Real.log b ≤ 2 * (1 + Real.log B) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hb : 1 < b := by linarith
  have hf : 1 < B := by linarith
  have hbb : b ≤ B ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ B - 2) (by linarith : 0 ≤ B)]
  have hBB : B ≤ b ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ b - 2) (by linarith : 0 ≤ b)]
  have h₁ := Real.log_le_log (by linarith : 0 < b) hbb
  have h₂ := Real.log_le_log (by linarith : 0 < B) hBB
  rw [Real.log_pow, Nat.cast_ofNat] at h₁ h₂
  exact ⟨hb, hf, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem margin_down {n L N i j t w : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y P : ℝ} (hi : IsRemaining n β ((L : ℝ)^i) x)
    (hj : IsRemaining n β ((L : ℝ)^j) y) (hij : i ≤ j) (hy : 1 ≤ y)
    (hP : 0 ≤ P) (hlarge : 2 * stiffGamma n L * P ≤ y * Real.log L)
    (hm : LocMargin L N j t w y P) : LocMargin L N i t w x P := by
  obtain ⟨u, hju, huN, ht, hw, hmar⟩ := hm
  refine ⟨u, by omega, huN, ht, hw, ?_⟩
  have hxy := remaining_anti hn hL hi hj hij
  have hx := (zero_lt_one.trans_le hy).trans_le hxy
  have hy₀ := zero_lt_one.trans_le hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy₀)
  rw [Real.log_div hx.ne' hy₀.ne', ← div_self hy₀.ne', ← sub_div] at hlog
  have hgap := (remaining_spacing hn hL hi hj hij hy).2
  have h1 : P * (Real.log x - Real.log y) ≤ (j - i : ℕ) * Real.log L := by
    have hh := mul_le_mul_of_nonneg_left hlog hP
    refine hh.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hy₀]
    have h2 := mul_le_mul_of_nonneg_left hgap hP
    have h3 := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) (j-i))
    nlinarith only [h2, h3]
  have hLpos : 0 < (L : ℝ) := by positivity
  have hmar' := Real.log_le_log (Real.rpow_pos_of_pos hy₀ _) hmar
  rw [Real.log_rpow hy₀, Real.log_pow] at hmar'
  apply (Real.strictMonoOn_log.le_iff_le (Real.rpow_pos_of_pos hx _) (pow_pos hLpos _)).1
  rw [Real.log_rpow hx, Real.log_pow]
  have hidx : ((u-i : ℕ) : ℝ) = ((u-j : ℕ) : ℝ) + ((j-i : ℕ) : ℝ) := by
    exact_mod_cast (show u-i = (u-j)+(j-i) by omega)
  rw [hidx, add_mul]
  linarith only [h1, hmar']

end SigmaModel.SpinPredictionBounds

