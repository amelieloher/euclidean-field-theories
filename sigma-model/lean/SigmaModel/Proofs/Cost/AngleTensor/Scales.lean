module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Statements.Cost.Angles

/-!
# Short terminal interval for the second harmonic

Choice of the truncation depth, the geometric error sum and the alignment
amplitude estimate in L5020–L5025.
-/

public section

namespace SigmaModel.CostAngleTensor

open Real SpinPredictionBounds

/-- The exponent of the degree-two amplitude. -/
theorem nu_two {n : ℕ} (hn : 3 ≤ n) :
    spinNu n 2 = (n : ℝ) / ((n : ℝ) - 2) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold spinNu harmonicExponent
  push_cast
  field_simp
  ring

theorem nu_two_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ spinNu n 2 ∧ spinNu n 2 ≤ 3 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [nu_two hn]
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- The discarded geometric sum is small at a logarithmic lag. -/
theorem geometric_tail {L : ℕ} (hL : 3 ≤ L) {B : ℝ} (hB : 1 ≤ B) (h : ℕ) :
    let d := ⌈log B / log L⌉₊
    let m := h - d
    (∑ i ∈ Finset.range m, (L : ℝ) ^ i / (L : ℝ) ^ h) ≤ B⁻¹ ∧
    ((h - m : ℕ) : ℝ) ≤ (1 + (log L)⁻¹) * (1 + log B) := by
  let d := ⌈log B / log L⌉₊
  let m := h - d
  change (∑ i ∈ Finset.range m, (L : ℝ) ^ i / (L : ℝ) ^ h) ≤ B⁻¹ ∧
    ((h - m : ℕ) : ℝ) ≤ (1 + (log L)⁻¹) * (1 + log B)
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog := log_nonneg hB
  have hlogL : 0 < log L := log_pos (by linarith)
  have hd : log B / log L ≤ d := Nat.le_ceil _
  have hd' : (d : ℝ) < log B / log L + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog hlogL.le)
  constructor
  · by_cases hm : m = 0
    · simp [hm, inv_nonneg.mpr (by linarith : 0 ≤ B)]
    have hsum : ∀ r : ℕ, (∑ i ∈ Finset.range r, (L : ℝ) ^ i) ≤ (L : ℝ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) r]
    have hmd : m + d = h := by omega
    have hbL : B ≤ (L : ℝ) ^ d := by
      apply (log_le_log_iff (by linarith) (pow_pos (by linarith) _)).mp
      rw [log_pow]
      exact (div_le_iff₀ hlogL).mp hd
    rw [← Finset.sum_div]
    calc
      _ ≤ (L : ℝ) ^ m / (L : ℝ) ^ h :=
        div_le_div_of_nonneg_right (hsum _) (by positivity)
      _ = ((L : ℝ) ^ d)⁻¹ := by
        rw [← hmd, pow_add]
        field_simp
      _ ≤ B⁻¹ := inv_anti₀ (by linarith) hbL
  · have : h - m ≤ d := by omega
    refine (Nat.cast_le.mpr this).trans (hd'.le.trans ?_)
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr hlogL.le]

/-- Comparing two amplitude endpoints in a short interval costs its length
divided by the terminal stiffness. -/
theorem amplitude_endpoint {n : ℕ} (hn : 3 ≤ n) {a b c : ℝ}
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    |spinAmplitude n 2 a b - spinAmplitude n 2 a c| ≤ 3 * (b - c) / c := by
  have hb : 0 < b := hc.trans_le hcb
  have ha : 0 < a := hb.trans_le hba
  obtain ⟨hν, hν'⟩ := nu_two_bounds hn
  have hb1 : b / a ≤ 1 := (div_le_one ha).mpr hba
  have hc1 : c / b ≤ 1 := (div_le_one hb).mpr hcb
  have hZ : 0 ≤ spinAmplitude n 2 a b := by unfold spinAmplitude; positivity
  have hZ1 : spinAmplitude n 2 a b ≤ 1 :=
    rpow_le_one (by positivity) hb1 hν
  have hp : (c / b) ^ spinNu n 2 ≤ 1 := rpow_le_one (by positivity) hc1 hν
  have he : spinAmplitude n 2 a c = spinAmplitude n 2 a b * (c / b) ^ spinNu n 2 := by
    unfold spinAmplitude
    rw [← mul_rpow (by positivity : 0 ≤ b / a) (by positivity : 0 ≤ c / b)]
    congr 1
    field_simp
  have hpow : (c / b) ^ (3 : ℕ) ≤ (c / b) ^ spinNu n 2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (by positivity) hc1 (by simpa using hν')
  have hnon : 0 ≤ 1 - c / b := sub_nonneg.mpr hc1
  have h3 : 1 - (c / b) ^ (3 : ℕ) ≤ 3 * (1 - c / b) := by
    nlinarith [mul_nonneg hnon (sq_nonneg (1 - c / b)),
      mul_nonneg (div_nonneg hc.le hb.le) (sq_nonneg (1 - c / b))]
  rw [he, ← mul_one_sub, abs_of_nonneg (mul_nonneg hZ (sub_nonneg.mpr hp))]
  calc
    _ ≤ 1 - (c / b) ^ spinNu n 2 :=
      mul_le_of_le_one_left (sub_nonneg.mpr hp) hZ1
    _ ≤ 3 * (1 - c / b) := by linarith
    _ = 3 * (b - c) / b := by field_simp
    _ ≤ 3 * (b - c) / c := div_le_div_of_nonneg_left (by linarith) hc hcb

/-- Uniform noise bounds for the interval ending at stiffness B. -/
theorem noise_bounds {B b : ℝ} (hB : 1 ≤ B) (hb : B / 2 ≤ b) :
    spinNoise b ≤ 2 * spinNoise B ∧
    spinNoise b ^ 2 ≤ 2 / B ∧ spinNoise b ^ 3 ≤ 8 / B ∧
    b ^ (-5 : ℝ) ≤ 32 / B ^ 5 := by
  have hb' : 0 < b := by linarith
  have hB' : 0 < B := by linarith
  have hg := noise_pos hB'
  have hgb := noise_pos hb'
  have hs : spinNoise b ^ 2 ≤ 2 / B := by
    rw [noise_sq hb', ← one_div]
    apply (div_le_div_iff₀ hb' hB').mpr
    linarith
  have h1 : spinNoise B ≤ 1 := by
    apply (sq_le_sq₀ hg.le zero_le_one).mp
    rw [noise_sq hB']
    simpa using inv_le_one_of_one_le₀ hB
  have h2 : spinNoise b ≤ 2 * spinNoise B := by
    apply (sq_le_sq₀ hgb.le (by positivity)).mp
    rw [mul_pow, noise_sq hB']
    rw [div_eq_mul_inv] at hs
    norm_num
    linarith [show 0 ≤ B⁻¹ from inv_nonneg.mpr hB'.le]
  refine ⟨h2, hs, ?_, ?_⟩
  · calc
      _ ≤ (2 * spinNoise B) ^ 3 := pow_le_pow_left₀ hgb.le h2 _
      _ = 8 * (spinNoise B ^ 2 * spinNoise B) := by ring
      _ ≤ 8 / B := by
        rw [noise_sq hB']
        have hh := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB'.le)
        rw [div_eq_mul_inv]
        linarith
  · rw [Real.rpow_neg hb'.le, Real.rpow_ofNat]
    have hm : (B / 2) ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ (by positivity) hb _
    have hh := inv_anti₀ (by positivity : 0 < (B / 2) ^ 5) hm
    refine hh.trans_eq ?_
    rw [div_pow]
    norm_num [div_eq_mul_inv]

/-- The error sum before the logarithmic terminal interval, with uniformly
bounded strength factors. -/
theorem truncated_error_sum {L : ℕ} (hL : 3 ≤ L) {B : ℝ} (hB : 1 ≤ B)
    (h : ℕ) (hh : (h : ℝ) ≤ 2 * B ^ (2 / 3 : ℝ)) :
    let m := h - ⌈log B / log L⌉₊
    (∑ i ∈ Finset.range m, ((2 * spinNoise B) * ((L : ℝ) ^ i / (L : ℝ) ^ h)
      + 32 / B ^ 5)) ≤ 66 / B := by
  intro m
  have hB' : 0 < B := by linarith
  have hg : spinNoise B ≤ 1 := by
    apply (sq_le_sq₀ (noise_pos hB').le zero_le_one).mp
    rw [noise_sq hB']
    simpa using inv_le_one_of_one_le₀ hB
  have hm : (m : ℝ) ≤ 2 * B := by
    have hm' : (m : ℝ) ≤ h := by exact_mod_cast Nat.sub_le _ _
    exact hm'.trans (hh.trans (mul_le_mul_of_nonneg_left
      (by simpa using rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1))
      (by norm_num)))
  have hgeo := (geometric_tail hL hB h).1
  have hterm : (m : ℝ) * (32 / B ^ 5) ≤ 64 / B := by
    calc
      _ ≤ (2 * B) * (32 / B ^ 5) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 64 / B ^ 4 := by field_simp; ring
      _ ≤ 64 / B := by
        apply div_le_div_of_nonneg_left (by norm_num) hB'
        simpa using pow_le_pow_right₀ hB (by norm_num : 1 ≤ 4)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  calc
    _ ≤ (2 * spinNoise B) * B⁻¹ + 64 / B :=
      add_le_add (mul_le_mul_of_nonneg_left hgeo (by unfold spinNoise; positivity)) hterm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hg (inv_nonneg.mpr hB'.le)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linarith

end SigmaModel.CostAngleTensor



