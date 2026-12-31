module

public import SigmaModel.Defs.Scales

/-!
# InitialDensityHalf: scale and energy estimates

The endpoint estimate in L1098–L1103, with the scales of L1016–L1020.
-/

public section

namespace SigmaModel.InitialHalf

theorem stiffness_lower {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (H : ℝ) (k : ℕ) :
    H ≤ stepH n L H k := by
  unfold stepH stiffGamma
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hγ : 0 ≤ ((n : ℝ) - 2) * Real.log L / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))

theorem scale_bounds {n L k : ℕ} {H P β : ℝ} (hH : Real.exp 1 ≤ stepH n L H k)
    (hP : 1 ≤ P) (hβ : stepH n L H k / 2 ≤ β) :
    let p := stepP n L H P k
    let u := stepU n L H P k
    let M := stepM n L H k
    1 ≤ p ∧ 0 < u ∧ 1 ≤ M ∧ (M : ℝ) + 1 ≤ 3 * p ^ 2 ∧
      p ^ 2 / 2 ≤ β * u ^ 2 := by
  dsimp only
  let h := stepH n L H k
  have hh : 0 < h := (Real.exp_pos _).trans_le hH
  have hx : 1 ≤ Real.log h := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hH
  have hp : Real.log h ≤ stepP n L H P k := by
    unfold stepP
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hP
  have hp1 := hx.trans hp
  have hu : 0 < stepU n L H P k := div_pos (zero_lt_one.trans_le hp1) (Real.sqrt_pos.2 hh)
  have hceil : Real.log h ^ 2 ≤ (stepM n L H k : ℝ) := Nat.le_ceil _
  have hceil' : (stepM n L H k : ℝ) < Real.log h ^ 2 + 1 :=
    Nat.ceil_lt_add_one (sq_nonneg _)
  have hx2 : 1 ≤ Real.log h ^ 2 := one_le_pow₀ hx
  have hM : 1 ≤ stepM n L H k := by
    exact_mod_cast (hx2.trans hceil)
  have hM' : (stepM n L H k : ℝ) + 1 ≤ 3 * stepP n L H P k ^ 2 := by
    have hs := pow_le_pow_left₀ (zero_le_one.trans hx) hp 2
    have hs' : 1 ≤ stepP n L H P k ^ 2 := one_le_pow₀ hp1
    linarith
  refine ⟨hp1, hu, hM, hM', ?_⟩
  unfold stepU
  rw [div_pow, Real.sq_sqrt hh.le]
  rw [← mul_div_assoc, le_div_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_right hβ (sq_nonneg (stepP n L H P k))]
  
theorem mask_range {h p R : ℝ} (hp : 1 ≤ p) (hR : 0 < R)
    (hh : Real.exp (2 * R + 4) ≤ h) :
    R * Real.log (2 / (p / √h)) + 3 ≤ (⌈Real.log h ^ 2⌉₊ : ℝ) := by
  have hh0 : 0 < h := (Real.exp_pos _).trans_le hh
  have hs : 0 < √h := Real.sqrt_pos.2 hh0
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx : 2 * R + 4 ≤ Real.log h := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh
  have hquot : 2 / (p / √h) ≤ 2 * √h := by
    rw [div_div_eq_mul_div, div_le_iff₀ hp0]
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * √h by positivity)]
  have hlog : Real.log (2 / (p / √h)) ≤ 1 + Real.log h / 2 := by
    refine (Real.log_le_log (by positivity) hquot).trans ?_
    rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt hh0.le]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine le_trans ?_ (Nat.le_ceil _)
  have hx0 : 0 ≤ Real.log h := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hlog hR.le
  have h₂ := mul_le_mul_of_nonneg_right (show R ≤ Real.log h / 2 by linarith) hx0
  have h₃ := mul_le_mul_of_nonneg_right (show 4 ≤ Real.log h by linarith) hx0
  nlinarith only [h₁, h₂, h₃, hx, hR]

theorem entropy_ratio {B C c p : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (_hc : 0 < c)
    (hp : 1 ≤ p) (hsize : B ≤ 338 * p ^ 4)
    (hlarge : 686 + 64 * C ≤ c * p) :
    B ^ 2 * Real.exp (64 * C - c * p ^ 2) ≤ Real.exp (-p ^ (1 / 4 : ℝ)) / 2 := by
  have hp0 := zero_lt_one.trans_le hp
  have hlog : Real.log B ≤ 342 * p := by
    refine (Real.log_le_log hB hsize).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 338 by norm_num)
    have h₂ := Real.log_le_sub_one_of_pos hp0
    linarith
  have hp' : p ^ (1 / 4 : ℝ) ≤ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp (show (1/4 : ℝ) ≤ 1 by norm_num)
  have hbig := mul_le_mul_of_nonneg_right hlarge hp0.le
  have hCp := mul_le_mul_of_nonneg_left hp (show 0 ≤ 64 * C by positivity)
  have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hex : 2 * Real.log B + (64 * C - c * p ^ 2) ≤
      -p ^ (1 / 4 : ℝ) - Real.log 2 := by nlinarith only [hlog, hp', hbig, hCp, hlog2, hp]
  calc
    _ = Real.exp (2 * Real.log B + (64 * C - c * p ^ 2)) := by
      rw [Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hB]
    _ ≤ Real.exp (-p ^ (1 / 4 : ℝ) - Real.log 2) := Real.exp_le_exp.mpr hex
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end SigmaModel.InitialHalf
