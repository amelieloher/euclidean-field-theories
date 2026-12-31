module

public import SigmaModel.Proofs.FieldLimit.Scale.Scale
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! The scale inequalities for FieldCouplingDirection, L7885–L7888 and L8184. -/

public section

namespace SigmaModel.FieldCouplingDirection

/-- The selected cell scale and all earlier stiffnesses meet the smoother's
threshold once the remaining stiffness is large enough. -/
theorem scale_bounds {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 4 ≤ L)
    {β r B c : ℝ} (hc : 0 < c) (hr : 2 ≤ r) (hB : 2 ≤ B)
    (hlarge : (6 * c + 1) ^ 3 ≤ B) (hrem : IsRemaining n β r B)
    (S : ℕ → ℝ) (hS : ∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) :
    let k := fieldLevel L r B
    let m := fieldSide L r B
    1 ≤ m ∧ 1 ≤ S k ∧ m ^ 2 ≤ (L : ℝ) ^ 2 * Real.sqrt (S k) ∧
      (∀ i ≤ k, 1 < S i ∧ 3 * c * mobEpsilon (S i) < 1 / 2) := by
  let k := fieldLevel L r B
  let m := fieldSide L r B
  obtain ⟨C, hC, hscale⟩ := FieldScale.proof n hn
  obtain ⟨-, hmin, -, b, hb, -, hBb, -, hmb⟩ := hscale L (by omega) 2 le_rfl β r B hB hrem
  have he : b = S k := isRemaining_unique hn hb (hS k le_rfl)
  rw [he] at hBb hmb
  have hb1 : 1 ≤ S k := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hm1 : 1 ≤ m := by
    apply le_trans _ hmin
    apply le_min (by linarith)
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hpow : (S k ^ (1 / 6 : ℝ)) ^ 2 ≤ Real.sqrt (S k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ S k),
      Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    norm_num
  refine ⟨hm1, hb1, ?_, ?_⟩
  · calc
      m ^ 2 ≤ ((L : ℝ) * S k ^ (1 / 6 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hmb 2
      _ ≤ _ := by rw [mul_pow]; gcongr
  · intro i hi
    have hbi := hS i hi
    have hbk := hS k le_rfl
    have hh : S k ≤ S i := by
      apply (logLength_strictMonoOn hn).le_iff_le hbk.2.2.1 hbi.2.2.1 |>.mp
      rw [hbk.2.2.2, hbi.2.2.2]
      have hpow' : (L : ℝ) ^ i ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hL1 hi
      linarith [Real.log_le_log (by positivity : 0 < (L : ℝ) ^ i) hpow']
    have hiB : B ≤ S i := hBb.trans hh
    have hi1 : 1 < S i := by linarith
    have hcub : 6 * c + 1 ≤ S i ^ (1 / 3 : ℝ) := by
      rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ 6 * c + 1)
        (by linarith : 0 ≤ S i) (by norm_num : (0 : ℝ) < 3)).mpr
      simpa only [show (3 : ℝ) = (↑(3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
        using hlarge.trans hiB
    refine ⟨hi1, ?_⟩
    rw [mobEpsilon, Real.rpow_neg (by linarith : 0 ≤ S i)]
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith

/-- Uniform arithmetic losses over the shifted time interval, using the
sixth-root cell scale. -/
theorem window_bounds {m b l s T u : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hl : 1 ≤ l) (hmb : m ^ 2 ≤ l ^ 2 * Real.sqrt b)
    (hs : s ≤ m ^ (1 / 32 : ℝ)) (hT : 0 < T) (hu : 0 ≤ u ∧ u ≤ s + T) :
    1 / Real.sqrt b ≤ l ^ 2 / m ^ 2 ∧
      Real.log (2 * m) / b ≤ 2 * l ^ 2 / m ∧
      Real.sqrt u / Real.sqrt b ≤ (1 + T) * l ^ 2 / m := by
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < m := by linarith
  have hroot : 1 ≤ Real.sqrt b := by
    simpa using Real.sqrt_le_sqrt hb
  have hrootb : Real.sqrt b ≤ b := by
    nlinarith [Real.sq_sqrt hb0.le]
  have hfirst : 1 / Real.sqrt b ≤ l ^ 2 / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using hmb
  have hs' : s ≤ m := hs.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1 / 32 : ℝ) ≤ 1))
  have hlog : Real.log (2 * m) ≤ 2 * m := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * m)]
  have hu' : Real.sqrt u ≤ (1 + T) * m := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have hd : 1 ≤ (1 + T) * m := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) hT.le]
      have he : u ≤ (1 + T) * m := by
        nlinarith [hu.2, mul_nonneg (sub_nonneg.mpr hm) hT.le]
      have hp : 0 ≤ (1 + T) * m := by positivity
      exact he.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp])
  refine ⟨hfirst, ?_, ?_⟩
  · calc
      _ ≤ 2 * m / b := div_le_div_of_nonneg_right hlog hb0.le
      _ ≤ 2 * m / Real.sqrt b := div_le_div_of_nonneg_left (by positivity)
        (by positivity) hrootb
      _ ≤ 2 * m * (l ^ 2 / m ^ 2) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hfirst) (by positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ ((1 + T) * m) / Real.sqrt b := div_le_div_of_nonneg_right hu' (by positivity)
      _ ≤ ((1 + T) * m) * (l ^ 2 / m ^ 2) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hfirst) (by positivity)
      _ = _ := by field_simp

end SigmaModel.FieldCouplingDirection
