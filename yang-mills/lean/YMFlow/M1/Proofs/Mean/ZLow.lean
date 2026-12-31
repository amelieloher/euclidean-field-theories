module

public import YMFlow.M1.Proofs.Mean.Flow
public import YMFlow.M1.Proofs.Mean.Zero
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Mean: `Z₀ ≥ exp(-Q)` with `Q = C α R⁴`

From `Z0_lower` with `s = min(τ/32, 2) ≥ s₀/√α` and `log α ≤ α`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constant `C₃ = |log csu| + d |log s₀| + d` with `d = N² - 1`. -/
def C3 (S : SUF N) (c : ℝ) : ℝ :=
  |Real.log S.csu| + ((N ^ 2 - 1 : ℕ) : ℝ) * |Real.log (min (c / 32) 2)| + ((N ^ 2 - 1 : ℕ) : ℝ)

theorem C3_nonneg (S : SUF N) (c : ℝ) : 0 ≤ C3 S c := by
  unfold C3; positivity

theorem a_lower {csu s₀ α s : ℝ} {d : ℕ} (hcsu : 0 < csu) (hs₀ : 0 < s₀) (hα : 1 ≤ α) (hs0 : 0 < s)
    (hs : s₀ / Real.sqrt α ≤ s) :
    Real.exp (-((|Real.log csu| + d * |Real.log s₀| + d) * α)) ≤ csu * s ^ d := by
  have hα0 : 0 < α := by linarith
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  have hlogs : Real.log s₀ - Real.log α / 2 ≤ Real.log s := by
    have h1 := Real.log_le_log (div_pos hs₀ hsq) hs
    rwa [Real.log_div hs₀.ne' hsq.ne', Real.log_sqrt hα0.le] at h1
  have hlα : Real.log α ≤ α := by linarith [Real.log_le_sub_one_of_pos hα0]
  have hlα0 : 0 ≤ Real.log α := Real.log_nonneg hα
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← Real.le_log_iff_exp_le (mul_pos hcsu (pow_pos hs0 d)), Real.log_mul hcsu.ne' (pow_pos hs0 d).ne',
    Real.log_pow]
  have h1 : |Real.log csu| ≤ |Real.log csu| * α := le_mul_of_one_le_right (abs_nonneg _) hα
  have h2 : (d : ℝ) * |Real.log s₀| ≤ d * |Real.log s₀| * α :=
    le_mul_of_one_le_right (by positivity) hα
  have h3 : (d : ℝ) * (Real.log α / 2) ≤ d * α := mul_le_mul_of_nonneg_left (by linarith) hd
  have h4 : (d : ℝ) * (Real.log s₀ - Real.log α / 2) ≤ d * Real.log s := mul_le_mul_of_nonneg_left hlogs hd
  have h5 : -|Real.log csu| ≤ Real.log csu := neg_abs_le _
  have h6 : -|Real.log s₀| ≤ Real.log s₀ := neg_abs_le _
  have h7 : (d : ℝ) * (-|Real.log s₀|) ≤ d * Real.log s₀ := mul_le_mul_of_nonneg_left h6 hd
  have h8 : (d : ℝ) * α ≤ d * α * α := le_mul_of_one_le_right (by positivity) hα
  nlinarith

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp : ℝ}

theorem Z0_exp (hb : Pointwise.Body F m hm Cp) (S : SUF N) {Cm : ℝ}
    (hCm : 8 * Cp * S.Clog + 4 * C3 S K.c ≤ Cm) (R : ℕ) :
    Real.exp (-(Cm * F.βs m * (R : ℝ) ^ 4)) ≤ F.Z0 m hm R := by
  have hα : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  obtain ⟨hτ, hτc⟩ := Lib.Gaussian.tau_lower (F.adm m hm)
  have hc : 0 < K.c := (F.adm m hm).W.c_pos
  have hsq1 : 1 ≤ Real.sqrt (F.βs m) := by
    rw [Real.one_le_sqrt]; linarith
  have hsq : 0 < Real.sqrt (F.βs m) := by linarith
  set s := min (F.tau m hm / 32) 2 with hs
  have hs0 : 0 < s := lt_min (by have := hτ; unfold Flow.tau at *; positivity) two_pos
  have hs₀ : 0 < min (K.c / 32) 2 := lt_min (by positivity) two_pos
  have hsl : min (K.c / 32) 2 / Real.sqrt (F.βs m) ≤ s := by
    refine le_min ?_ ?_
    · calc min (K.c / 32) 2 / Real.sqrt (F.βs m) ≤ (K.c / 32) / Real.sqrt (F.βs m) :=
            div_le_div_of_nonneg_right (min_le_left _ _) hsq.le
        _ = (K.c / Real.sqrt (F.βs m)) / 32 := by ring
        _ ≤ F.tau m hm / 32 := by
            have := hτc
            unfold Flow.tau
            linarith
    · calc min (K.c / 32) 2 / Real.sqrt (F.βs m) ≤ min (K.c / 32) 2 :=
            div_le_self hs₀.le hsq1
        _ ≤ 2 := min_le_right _ _
  have hZ := Z0_lower hb S (R := R) hs0 (min_le_left _ _) (min_le_right _ _)
  have ha := a_lower (d := N ^ 2 - 1) S.csu_pos hs₀ (by linarith) hs0 hsl
  have ha' : Real.exp (-(C3 S K.c * F.βs m)) ≤ S.csu * s ^ (N ^ 2 - 1) := ha
  have hpow : Real.exp (-(C3 S K.c * F.βs m)) ^ (4 * R ^ 4) ≤ (S.csu * s ^ (N ^ 2 - 1)) ^ (4 * R ^ 4) :=
    pow_le_pow_left₀ (Real.exp_pos _).le ha' _
  rw [← Real.exp_nat_mul] at hpow
  refine le_trans ?_ hZ
  calc Real.exp (-(Cm * F.βs m * (R : ℝ) ^ 4))
      ≤ Real.exp (-(Cp * F.βs m * (S.Clog * (2 * (4 * (R : ℝ) ^ 4))))) *
          Real.exp ((((4 * R ^ 4 : ℕ)) : ℝ) * -(C3 S K.c * F.βs m)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        push_cast
        have h3 := C3_nonneg S K.c
        have hR4 : (0 : ℝ) ≤ (R : ℝ) ^ 4 := by positivity
        have : 0 ≤ (Cm - (8 * Cp * S.Clog + 4 * C3 S K.c)) * F.βs m * (R : ℝ) ^ 4 :=
          mul_nonneg (mul_nonneg (by linarith) hα0.le) hR4
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

end YMFlow.M1.Mean
