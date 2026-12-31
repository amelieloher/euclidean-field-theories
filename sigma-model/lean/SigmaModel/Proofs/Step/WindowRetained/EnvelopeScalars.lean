module

public import SigmaModel.Proofs.Step.WindowRetained.OriginPhysicalTail

/-! Polynomial absorption for the regional retained-factor estimates,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

theorem label_envelope_scalar {T w : ℝ} (hT : 65540 ≤ T) (hw : 0 ≤ w) :
    9*T^280000*w ≤ T^600000*w := by
  have hT₁ : 1 ≤ T := by linarith
  apply mul_le_mul_of_nonneg_right _ hw
  calc
    _ ≤ T*T^280000 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T^280001 := by rw [← pow_succ']
    _ ≤ _ := pow_le_pow_right₀ hT₁ (by decide)

theorem origin_envelope_scalar {T : ℝ} (hT : 65540 ≤ T) :
    (9*T^280000)*(15*T^6) ≤ T^600000 := by
  have hT₁ : 1 ≤ T := by linarith
  calc
    _ = 135*T^280006 := by ring
    _ ≤ T*T^280006 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T^280007 := by rw [← pow_succ']
    _ ≤ _ := pow_le_pow_right₀ hT₁ (by decide)

theorem repetition_envelope_scalar {T : ℝ} (hT : 65540 ≤ T) :
    (2*(9*T^280000)+(9:ℝ)^11*(Nat.factorial 8:ℝ)*(9*T^280000)^2)*(15*T^6)^2 ≤
      T^600000 := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hc : (9:ℝ)^11*(Nat.factorial 8:ℝ) ≤ T^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 65540) hT 4
    norm_num [Nat.factorial] at h ⊢
    linarith
  have hd : 9*T^280000 ≤ T*T^280000 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT₀ _)
  have hd' : 2*(9*T^280000) ≤ T*T^280000 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT₀ _)
  have hq : 15*T^6 ≤ T*T^6 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT₀ _)
  calc
    _ ≤ (T*T^280000+T^4*(T*T^280000)^2)*(T*T^6)^2 :=
      mul_le_mul (add_le_add hd'
        (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hd 2)
          (sq_nonneg _) (pow_nonneg hT₀ _)))
        (pow_le_pow_left₀ (by positivity) hq 2) (sq_nonneg _) (by positivity)
    _ = (T^280001+T^560006)*T^14 := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ (T^560006+T^560006)*T^14 := by gcongr; omega
    _ ≤ T*T^560006*T^14 := by rw [← two_mul]; gcongr; linarith
    _ = T^560021 := by ring
    _ ≤ _ := pow_le_pow_right₀ hT₁ (by decide)

theorem formal_envelope_scalar {T C K a : ℝ} (hT : 65540 ≤ T)
    (_hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hCT : C ≤ T) (hKT : K ≤ T) (haT : a ≤ T) :
    C*K*a^6000 ≤ T^6002 := by
  have hT₀ : 0 ≤ T := by linarith
  calc
    _ ≤ T*T*T^6000 :=
      mul_le_mul (mul_le_mul hCT hKT hK hT₀) (pow_le_pow_left₀ ha haT _) (pow_nonneg ha _)
        (mul_nonneg hT₀ hT₀)
    _ = _ := by ring

end SigmaModel.WindowRetained
