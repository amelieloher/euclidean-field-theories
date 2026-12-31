module

public import SigmaModel.Proofs.Mob.RadialReduction.TupleScaleBounds
public import SigmaModel.Proofs.Mob.RadialReduction.ShortInterval

/-! L5227–L5240. The averaging gap pays for the error on the logarithmic interval. -/

public section

namespace SigmaModel.MobRadialReduction

theorem gap_radius {b M : ℝ} (hb : 16 ≤ b) (hM : 2 < M) {L k : ℕ}
    (hgap : b^(M+10) ≤ (L:ℝ)^k) :
    4*(⌈2*b⌉₊+1) ≤ L^k := by
  have hb₁ : 1 ≤ b := by linarith
  have hc : (⌈2*b⌉₊:ℝ) ≤ 2*b+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh : b^2 ≤ b^(M+10) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb₁ (by push_cast; linarith)
  have h : (4:ℝ)*((⌈2*b⌉₊:ℝ)+1) ≤ (L:ℝ)^k := by
    nlinarith only [hc,hgap,hh,hb,sq_nonneg (b-16)]
  exact_mod_cast h

theorem gap_error {b M N : ℝ} (hb : 1 ≤ b) (hN : b^(M+10) ≤ N) :
    b^6/N+b^(-M-5) ≤ 2*b^(-M-4) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hN₀ := (Real.rpow_pos_of_pos hb₀ (M+10)).trans_le hN
  have hh : b^6/N ≤ b^(-M-4) := by
    calc
      _ ≤ b^6/b^(M+10) := div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hb₀ _) hN
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_sub hb₀]
        congr 1
        push_cast
        ring
  have hh' : b^(-M-5) ≤ b^(-M-4) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  linarith

theorem interval_error {b M C c : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (m : ℕ) (hm : (m:ℝ) ≤ c*Real.log b) :
    (m:ℝ)*(2*C*b^(-M-4)) ≤ (2*c*C)*b^(-M-3) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hlog : Real.log b ≤ b := Real.log_le_sub_one_of_pos hb₀ |>.trans (by linarith)
  calc
    _ ≤ (c*b)*(2*C*b^(-M-4)) := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hlog hc)) (by positivity)
    _ = _ := by
      rw [show c*b*(2*C*b^(-M-4)) = (2*c*C)*(b*b^(-M-4)) by ring]
      have hpow : b*b^(-M-4) = b^(-M-3) := by
        calc
          _ = b^(1:ℝ)*b^(-M-4) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hb₀]; congr 1; ring
      rw [hpow]

end SigmaModel.MobRadialReduction
