module

public import SigmaModel.Statements.Exp.Scales

/-!
# Absorption of polynomial and volume costs for MarkedValue (L1570, L1576)
-/

public section

namespace SigmaModel.MarkedValue

theorem strength_log {X : StepData} {Cl : StepClass} {n L k : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} (hX : X.IsRegular Cl n L σ a W Kc P H k)
    (hb : 1 ≤ X.b) :
    Real.log X.b ≤ (X.M : ℝ) + 2 := by
  have hb' : 0 < X.b := zero_lt_one.trans_le hb
  have hH : 0 < stepH n L H k := by linarith [hX.strength.2]
  have hlog := Real.log_le_log hb' hX.strength.2
  rw [Real.log_mul (by norm_num) hH.ne'] at hlog
  have hM : Real.log (stepH n L H k) ^ 2 ≤ X.M := by
    rw [hX.scaleM.1]
    exact Nat.le_ceil _
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    sq_nonneg (Real.log (stepH n L H k) - 1)]

theorem large_u {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) :
    X.u * X.big ^ (m + 2) ≤ 1 / (100 * K ^ 2) := by
  have hbig := h.normal.big
  have hbig' : 0 < X.big := zero_lt_one.trans_le hbig
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hpow : X.big ^ (m + 3) ≤ X.big ^ (m + 4) :=
    pow_le_pow_right₀ hbig (by omega)
  have h₁ : X.u * X.big ^ (m + 2) ≤ 2 * (X.eps * X.big ^ (m + 4)) := by
    calc
      _ ≤ 2 * (X.eps * X.p) * X.big ^ (m + 2) :=
        mul_le_mul_of_nonneg_right h.window.2 (by positivity)
      _ ≤ 2 * (X.eps * X.big) * X.big ^ (m + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp he) (by norm_num)) (by positivity)
      _ = 2 * (X.eps * X.big ^ (m + 3)) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow he) (by norm_num)
  have hq : 200 * K ^ 2 ≤ 1000 * K ^ 4 := by
    have hp := pow_le_pow_right₀ hK (show 2 ≤ 4 by decide)
    nlinarith
  apply (le_div_iff₀ (by positivity : 0 < 100 * K ^ 2)).mpr
  calc
    _ ≤ 2 * (X.eps * X.big ^ (m + 4)) * (100 * K ^ 2) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (200 * K ^ 2) * (X.eps * X.big ^ (m + 4)) := by ring
    _ ≤ 1000 * K ^ 4 * (X.eps * X.big ^ (m + 4)) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ 1 := by convert h.small using 1; ring

theorem u_small {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) :
    K * X.u ≤ 1 / 4 := by
  have hU := large_u hK h
  have hu : X.u ≤ X.u * X.big ^ (m + 2) :=
    le_mul_of_one_le_right h.ratioU.1.le (one_le_pow₀ h.normal.big)
  have hh : X.u * (100 * K ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hu.trans hU)
  have hk2 : K ≤ K ^ 2 := le_self_pow₀ hK (by decide)
  have hle := mul_le_mul_of_nonneg_left (show 4 * K ≤ 100 * K ^ 2 by linarith) h.ratioU.1.le
  nlinarith

theorem range_large {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) : 20 * K ≤ X.M := by
  have hp : K ≤ K ^ 4 := le_self_pow₀ hK (by decide)
  linarith [h.range.1]

theorem mask_large {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4))
    (hR : 0 ≤ X.S.rStar) (hRK : X.S.rStar ≤ K) (hside : (X.g.side : ℝ) ≤ K)
    (hsidePos : 0 < X.g.side) :
    X.S.rStar * Real.log (2 / X.u) ≤ X.M ∧
      X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side := by
  have hu := h.ratioU.1
  have hu' := hu.trans_le h.ratioU.2.1
  have hu₁ : X.u ≤ 1 / 4 :=
    (le_mul_of_one_le_left hu.le hK).trans (u_small hK h)
  have hlog : 0 ≤ Real.log (2 / X.u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by linarith))
  have hmono : Real.log (2 / X.u') ≤ Real.log (2 / X.u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hu h.ratioU.2.1)
  have h₁ : K ^ 2 ≤ 1000 * K ^ 4 := by
    have hp := pow_le_pow_right₀ hK (show 2 ≤ 4 by decide)
    linarith [show 0 ≤ K ^ 4 by positivity]
  have h₂ : X.S.rStar * (X.g.side : ℝ) ≤ K ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hRK hside (Nat.cast_nonneg _) (zero_le_one.trans hK)
  have h₃ : K ≤ K ^ 2 := le_self_pow₀ hK (by decide)
  refine ⟨(mul_le_mul_of_nonneg_right (hRK.trans (h₃.trans h₁)) hlog).trans h.mask, ?_⟩
  have hp : (0 : ℝ) < X.g.side := by exact_mod_cast hsidePos
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (X.S.rStar * Real.log (2 / X.u)) * X.g.side :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hR) hp.le
    _ = (X.S.rStar * X.g.side) * Real.log (2 / X.u) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (h₂.trans h₁) hlog).trans h.mask

theorem square_absorb {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) :
    5 * K ^ 2 * X.big ^ (m + 2) * X.u ^ 2 ≤ 1 / (2 * K) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hU := (le_div_iff₀ (by positivity : 0 < 100 * K ^ 2)).mp (large_u hK h)
  have h₁ := mul_le_mul_of_nonneg_right hU h.ratioU.1.le
  have h₂ := u_small hK h
  have h₃ : X.u ≤ 1 / (4 * K) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  calc
    _ ≤ X.u / 20 := by nlinarith
    _ ≤ (1 / (4 * K)) / 20 := div_le_div_of_nonneg_right h₃ (by norm_num)
    _ ≤ _ := by
      field_simp
      nlinarith

theorem volume_absorb {X : StepData} {K : ℝ} {m : ℕ} (hK : 1 ≤ K)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) :
    10 * K ^ 2 * (X.M : ℝ) ^ 3 ≤ X.p ^ 2 / (16 * K) := by
  have hM : (1 : ℝ) ≤ X.M := by linarith [range_large hK h]
  have hpow := pow_le_pow_right₀ hM (show 3 ≤ m + 4 by omega)
  have hp := le_self_pow₀ h.one_le_p (show 2 ≠ 0 by decide)
  have hKp := pow_le_pow_right₀ hK (show 3 ≤ 4 by decide)
  apply (le_div_iff₀ (by positivity : 0 < 16 * K)).mpr
  calc
    _ = 160 * K ^ 3 * (X.M : ℝ) ^ 3 := by ring
    _ ≤ 1000 * K ^ 4 * (X.M : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ K ^ 4 by positivity]) (by positivity)
    _ ≤ 1000 * K ^ 4 * (X.M : ℝ) ^ (m + 4) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ X.p := h.cost
    _ ≤ _ := hp

theorem strength_gain {X : StepData} {m : ℕ} {K : ℝ} (h : X.IsLarge m K) :
    X.p ^ 2 ≤ 4 * X.b * X.u ^ 2 := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have hu := h.ratioU.1
  have hp : 0 ≤ X.p := zero_le_one.trans h.one_le_p
  have hs : X.p ≤ 2 * X.u * √X.b := by
    have hh := h.window.1
    unfold StepData.eps at hh
    have hs' := Real.sqrt_pos.2 hb
    rwa [mul_comm (√X.b)⁻¹, ← div_eq_mul_inv, div_le_iff₀ hs'] at hh
  have hh := (sq_le_sq₀ hp (by positivity)).2 hs
  rw [mul_pow, mul_pow, Real.sq_sqrt hb.le] at hh
  nlinarith

end SigmaModel.MarkedValue

