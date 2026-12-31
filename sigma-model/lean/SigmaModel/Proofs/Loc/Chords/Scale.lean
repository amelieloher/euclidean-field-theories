module

public import SigmaModel.Statements.Loc.Chords

/-! Stiffness comparison and lag bounds for `LocChordWindow` (L3100-L3106). -/

public section

namespace SigmaModel.LocChordWindow

theorem logLagUpper {C b : ℝ} (hC : 0 ≤ C) (hb : Real.exp 1 ≤ b) :
    (locLag C b : ℝ) ≤ (2 * C + 1) * Real.sqrt b := by
  have hb₀ := (Real.exp_pos _).trans_le hb
  have hs : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb₀).mpr hb
  have hsb : 1 ≤ Real.sqrt b := by
    have h : 1 ≤ b := (Real.one_le_exp_iff.mpr zero_le_one).trans hb
    simpa using Real.sqrt_le_sqrt h
  have hlog : Real.log b ≤ 2 * Real.sqrt b := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hb₀)
    rw [Real.log_sqrt hb₀.le] at hh
    linarith
  have hll : Real.log (Real.log b) ≤ 2 * Real.sqrt b := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log b by linarith)]
  have hc₀ : 0 ≤ C * Real.log (Real.log b) := mul_nonneg hC (Real.log_nonneg hs)
  unfold locLag
  linarith [Nat.ceil_lt_add_one hc₀, mul_le_mul_of_nonneg_left hll hC]


theorem strengthInLag {n : ℕ} {s : StepScales n} {b : ℕ → ℝ}
    {i k : ℕ} {C : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ stiffGamma n s.L)
    (hi : i ≤ k) (hk : k ≤ s.N) (hlag : k ≤ i + locLag C (b i))
    (hbi : s.InRange i (b i)) (hbk : s.InRange k (b k))
    (hb : Real.exp 1 ≤ b i) (hbig : (4 * stiffGamma n s.L * (2 * C + 1)) ^ 2 ≤ b i) :
    b i / 8 ≤ b k ∧ b k ≤ 4 * b i := by
  let γ := stiffGamma n s.L
  have hγ' : 0 ≤ γ := hγ
  have hh : s.h i - s.h k = γ * ((k : ℝ) - i) := by
    unfold StepScales.h stepH
    rw [Nat.cast_sub (hi.trans hk), Nat.cast_sub hk]
    dsimp [γ]
    ring
  have hki : (k : ℝ) - i ≤ (locLag C (b i) : ℝ) := by
    have he : (k : ℝ) ≤ (i : ℝ) + (locLag C (b i) : ℝ) := by exact_mod_cast hlag
    linarith
  have hsq : 4 * γ * (2 * C + 1) ≤ Real.sqrt (b i) := by
    have he := Real.sqrt_le_sqrt hbig
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 4 * γ * (2 * C + 1))] at he
  have hsmall : γ * ((k : ℝ) - i) ≤ b i / 4 := by
    have hprod := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (b i))
    have hs := Real.sq_sqrt (le_of_lt ((Real.exp_pos _).trans_le hb))
    have hbound := mul_le_mul_of_nonneg_left (hki.trans (logLagUpper hC hb)) hγ'
    nlinarith only [hprod, hs, hbound]
  have hδ : 0 ≤ γ * ((k : ℝ) - i) :=
    mul_nonneg hγ' (sub_nonneg.mpr (by exact_mod_cast hi))
  exact ⟨by linarith [hbi.2, hbk.1], by linarith [hbi.1, hbk.2]⟩


theorem logStrengthInLag {b b' : ℝ} (hb : 0 < b)
    (hs : 4 * Real.log 8 ≤ Real.log b) (hlo : b / 8 ≤ b') (hhi : b' ≤ 4 * b) :
    3 / 4 * Real.log b ≤ Real.log b' ∧ Real.log b' ≤ 2 * Real.log b := by
  have hlow := Real.log_le_log (show 0 < b / 8 by positivity) hlo
  have hup := Real.log_le_log ((show 0 < b / 8 by positivity).trans_le hlo) hhi
  rw [Real.log_div hb.ne' (by norm_num : (8 : ℝ) ≠ 0)] at hlow
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hb.ne'] at hup
  have h₄ := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 8)
  have h₈ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
  exact ⟨by linarith, by linarith⟩


theorem momentOrderInLag {a s t : ℝ} (hs : 0 ≤ s) (hst : 3 / 4 * s ≤ t)
    (ha : a ≤ s ^ (3 / 2 : ℝ)) : a ≤ 2 * t ^ (3 / 2 : ℝ) := by
  have hcoef : (1 : ℝ) ≤ 2 * (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) ≤ 1) (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ))
    rw [Real.rpow_natCast] at hh
    norm_num at hh
    linarith
  calc
    a ≤ s ^ (3 / 2 : ℝ) := ha
    _ ≤ (2 * (3 / 4 : ℝ) ^ (3 / 2 : ℝ)) * s ^ (3 / 2 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hs _)
    _ = 2 * ((3 / 4 : ℝ) * s) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hs, mul_assoc]
    _ ≤ _ := by gcongr


theorem halfLagPow {C s : ℝ} {h : ℕ} (hC : 8 / Real.log 2 < C)
    (hs : 1 ≤ s) (hh : 1 ≤ h) (hceil : C * Real.log s ≤ (h : ℝ)) :
    (1 / 2 : ℝ) ^ (h - 1) * s ^ 8 ≤ 2 := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 8 ≤ C * Real.log 2 := (div_lt_iff₀ hlog₂).mp hC |>.le
  have hlog := mul_le_mul_of_nonneg_right hcoeff (Real.log_nonneg hs)
  have hcount := mul_le_mul_of_nonneg_right hceil hlog₂.le
  have hr : 0 < (1 / 2 : ℝ) ^ h * s ^ 8 := by positivity
  have hprod : (1 / 2 : ℝ) ^ h * s ^ 8 ≤ 1 := by
    apply (Real.log_le_log_iff hr zero_lt_one).mp
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [one_div, Real.log_inv]
    norm_num
    nlinarith only [hlog, hcount]
  have he : h - 1 + 1 = h := by omega
  nth_rw 1 [← he] at hprod
  rw [pow_succ] at hprod
  linarith only [hprod]


theorem terminalErrorAbsorb {b b' c p : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hs : 1 ≤ Real.log b)
    (hbig : 4 / (c * (3 / 4) ^ 16) ≤ Real.log b)
    (hlo : 3 / 4 * Real.log b ≤ Real.log b') (hhi : b' ≤ 4 * b)
    (hp' : p ≤ Real.log b ^ (3 / 2 : ℝ)) :
    2 * Real.sqrt b' * Real.exp (-(c * Real.log b' ^ 16) / (2 * p)) ≤
      4 * Real.exp (-(Real.log b ^ 8) / p) := by
  let s := Real.log b
  have hs' : 1 ≤ s := hs
  have hs₂ : s ≤ s ^ 8 := by simpa using pow_le_pow_right₀ hs' (by omega : 1 ≤ 8)
  have hs₃ : s ^ 3 ≤ s ^ 8 := pow_le_pow_right₀ hs' (by omega)
  have hep : p ≤ s ^ 2 := hp'.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))
  have hpe : p * s ≤ s ^ 8 := calc
    _ ≤ s ^ 2 * s := mul_le_mul_of_nonneg_right hep (by linarith)
    _ = s ^ 3 := by ring
    _ ≤ _ := hs₃
  let d : ℝ := c * (3 / 4) ^ 16
  have hd : 0 < d := by dsimp [d]; positivity
  have hsbig : 4 ≤ d * s ^ 8 := by
    have h := (div_le_iff₀ hd).mp (show 4 / d ≤ s from hbig)
    exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hs₂ hd.le)
  have htail : d * s ^ 16 ≤ c * Real.log b' ^ 16 := by
    dsimp [d]
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hlarge : 4 * s ^ 8 ≤ c * Real.log b' ^ 16 :=
    (mul_le_mul_of_nonneg_right hsbig (pow_nonneg (by linarith : 0 ≤ s) _)).trans
      (by simpa only [mul_assoc, ← pow_add, show 8 + 8 = 16 by decide] using htail)
  have hsqrt : 2 * Real.sqrt b' ≤ 4 * Real.sqrt b := by
    have h := Real.sqrt_le_sqrt hhi
    have hsqrt₄ : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) b, hsqrt₄] at h
    linarith
  calc
    _ ≤ (4 * Real.sqrt b) * Real.exp (-(c * Real.log b' ^ 16) / (2 * p)) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.exp_nonneg _)
    _ = 4 * Real.exp (s / 2 - c * Real.log b' ^ 16 / (2 * p)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [s]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      change s / 2 - c * Real.log b' ^ 16 / (2 * p) ≤ -(s ^ 8) / p
      apply (le_div_iff₀ hp).mpr
      rw [sub_mul, show c * Real.log b' ^ 16 / (2 * p) * p =
        c * Real.log b' ^ 16 / 2 by field_simp]
      nlinarith only [hpe, hlarge, pow_nonneg (by linarith : 0 ≤ s) 8]

end SigmaModel.LocChordWindow
