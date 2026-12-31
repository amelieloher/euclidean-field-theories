module

public import SigmaModel.Statements.Gap.OpeningParts
public import SigmaModel.Proofs.Gap.GoodRing.Ring
public import SigmaModel.Proofs.Tools.Chain.Scales

/-!
# GapOpeningScalar, P2:L5945–5948

The failure probability over all opening trials is eventually at most any prescribed inverse
power of the radius.
-/

public section

namespace SigmaModel.GapOpeningScalar

open Filter

private theorem trial_count_lower (r d : ℕ) (hr : 4 ≤ r) (hd : 0 < d) :
    (r : ℝ) ≤ 4 * (((3 * r / 4 - r / 4) / d : ℕ) + 1) * (d : ℝ) := by
  let n := 3 * r / 4 - r / 4
  have hn : r ≤ 4 * n := by dsimp [n]; omega
  have hdiv := Nat.div_add_mod n d
  have hmod := Nat.mod_lt n hd
  have hround : n ≤ (n / d + 1) * d := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / d)]
    omega
  have hbound := hn.trans (Nat.mul_le_mul_left 4 hround)
  rw [← Nat.mul_assoc] at hbound
  exact_mod_cast hbound

private theorem trial_count_log_lower (M : ℝ) (C₂ r : ℕ) (hM : 1 ≤ M) (hC₂ : 1 ≤ C₂)
    (hr : 4 ≤ r) (hlog : 1 ≤ Real.log r)
    (hsmall : Real.log r ^ (2 : ℕ) ≤
      (8 * (C₂ : ℝ) * (M + 1))⁻¹ * (r : ℝ) ^ (1 / 2 : ℝ)) :
    M * Real.log r * (r : ℝ) ^ (1 / 2 : ℝ) ≤
      ((3 * r / 4 - r / 4) / (C₂ * ⌈Real.log r⌉₊) : ℕ) := by
  let L := Real.log r
  let s := (r : ℝ) ^ (1 / 2 : ℝ)
  let d := C₂ * ⌈L⌉₊
  let m := (3 * r / 4 - r / 4) / d
  have hL : 1 ≤ L := hlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hs1 : 1 ≤ s := Real.one_le_rpow hr1 (by norm_num)
  have hsq : s * s = (r : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_add hrpos]
    norm_num
  have hCpos : 0 < C₂ := hC₂
  have hd : 0 < d := Nat.mul_pos hCpos (Nat.ceil_pos.mpr hLpos)
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hceil : (⌈L⌉₊ : ℝ) ≤ 2 * L := by
    have hc := Nat.ceil_lt_add_one hLpos.le
    linarith
  have hdle : (d : ℝ) ≤ 2 * (C₂ : ℝ) * L := by
    dsimp [d]
    push_cast
    calc _ ≤ (C₂ : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
      _ = _ := by ring
  have hscale : 8 * (C₂ : ℝ) * (M + 1) * L ^ 2 ≤ s := by
    let K := 8 * (C₂ : ℝ) * (M + 1)
    have hCpos' : (0 : ℝ) < C₂ := by exact_mod_cast hCpos
    have hMpos : 0 < M + 1 := by linarith
    have hK : 0 < K := by positivity
    change K * L ^ 2 ≤ s
    calc K * L ^ 2 ≤ K * (K⁻¹ * s) := mul_le_mul_of_nonneg_left hsmall hK.le
      _ = s := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  have hm : (M + 1) * L * s ≤ (m : ℝ) + 1 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * (d : ℝ) by positivity)).mp
    calc
      4 * (d : ℝ) * ((M + 1) * L * s) ≤ 4 * (2 * (C₂ : ℝ) * L) * ((M + 1) * L * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdle (by norm_num))
          (by positivity)
      _ = (8 * (C₂ : ℝ) * (M + 1) * L ^ 2) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right hscale (zero_le_one.trans hs1)
      _ = r := hsq
      _ ≤ 4 * (d : ℝ) * ((m : ℝ) + 1) := by
        simpa only [mul_right_comm] using trial_count_lower r d hr hd
  have hLs : 1 ≤ L * s := one_le_mul_of_one_le_of_one_le hL hs1
  change M * L * s ≤ (m : ℝ)
  linarith only [hm, hLs, show (M + 1) * L * s = M * L * s + L * s by ring]

theorem proof : GapOpeningScalar.Stmt := by
  intro M C₂ hM hC₂
  let K := 8 * (C₂ : ℝ) * (M + 1)
  have hCpos : (0 : ℝ) < C₂ := by exact_mod_cast (show 0 < C₂ from hC₂)
  have hMpos : 0 < M + 1 := by linarith
  have hK : 0 < K := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and
      (Tools.eventually_log_rpow_le (2 : ℕ) (a := 1 / 2) (ε := K⁻¹)
        (by norm_num) (inv_pos.mpr hK)))
  refine ⟨1, max 4 ⌈R⌉₊, zero_lt_one, le_max_left _ _, ?_⟩
  intro r hr
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
  have hrR : R ≤ (r : ℝ) :=
    (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 4 ⌈R⌉₊).trans hr)
  obtain ⟨hlog, hsmall⟩ := hR r hrR
  rw [Real.rpow_natCast] at hsmall
  have hm := trial_count_log_lower M C₂ r hM hC₂ hr4 hlog hsmall
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  let s := (r : ℝ) ^ (1 / 2 : ℝ)
  let m := (3 * r / 4 - r / 4) / (C₂ * ⌈Real.log r⌉₊)
  have hs1 : 1 ≤ s := Real.one_le_rpow hr1 (by norm_num)
  have hp : (r : ℝ) ^ (-(1 / 2) : ℝ) = s⁻¹ := Real.rpow_neg hrpos.le _
  have hnonneg : 0 ≤ 1 - s⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hs1)
  have hstep : 1 - s⁻¹ ≤ Real.exp (-s⁻¹) := by linarith [Real.add_one_le_exp (-s⁻¹)]
  rw [hp, one_mul]
  change (1 - s⁻¹) ^ m ≤ _
  calc
    _ ≤ Real.exp (-s⁻¹) ^ m := pow_le_pow_left₀ hnonneg hstep _
    _ ≤ (r : ℝ) ^ (-M) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hrpos, Real.exp_le_exp]
      have hms : M * Real.log r ≤ (m : ℝ) * s⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le hs1)]
        exact hm
      linarith

end SigmaModel.GapOpeningScalar
