module

public import SigmaModel.Proofs.Exp.FarPrediction.Moments

/-! Absorbing the polynomial rotation and load factors in the exponential graph
weight (L2070–L2074, L2086–L2092). -/

public section

namespace SigmaModel.Nominal

/-- Polynomial costs of degree at most seventy use a quarter of the available
exponential length budget. -/
theorem graph_weight_decay {s σ J D U a t w : ℝ} {k : ℕ}
    (_hσ : 0 < σ) (hJ : 0 ≤ J) (_hD : 0 ≤ D) (hU : 0 ≤ U) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (_hw : 0 ≤ w) (hk : k ≤ 6)
    (hpoly : (1+t)^70 ≤ D*Real.exp (σ/8*t))
    (hload : w ≤ Real.exp s*Real.exp (σ*t/8)) :
    w*(9*((1+32*t)^8)^8*(J*U*t^k*a)) ≤
      (9*J*32^64*D*Real.exp s*U)*(a*Real.exp (σ*t/2))*Real.exp (-σ*t/4) := by
  have ht' : 1 ≤ 1+t := le_add_of_nonneg_right ht
  have hpow : t^k ≤ (1+t)^6 :=
    (pow_le_pow_left₀ ht (by linarith) k).trans (pow_le_pow_right₀ ht' hk)
  have hp : (1+32*t)^64*t^k ≤ 32^64*(D*Real.exp (σ/8*t)) := by
    calc
      _ ≤ (32*(1+t))^64*(1+t)^6 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 64) hpow
          (by positivity) (by positivity)
      _ = 32^64*(1+t)^70 := by rw [mul_pow, mul_assoc, ← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)
  have hex : Real.exp (σ*t/8)*Real.exp (σ/8*t) =
      Real.exp (σ*t/2)*Real.exp (-σ*t/4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [show 9*((1+32*t)^8)^8*(J*U*t^k*a) =
    9*J*U*a*((1+32*t)^64*t^k) by rw [← pow_mul]; ring]
  have h9 : 0 ≤ 9*J*U*a := by positivity
  have hp0 : 0 ≤ (1+32*t)^64*t^k :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) ht)) _) (pow_nonneg ht _)
  calc
    _ ≤ (Real.exp s*Real.exp (σ*t/8))*(9*J*U*a*(32^64*(D*Real.exp (σ/8*t)))) :=
      mul_le_mul hload (mul_le_mul_of_nonneg_left hp h9)
        (mul_nonneg h9 hp0) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = (9*J*32^64*D*Real.exp s*U)*a*(Real.exp (σ*t/8)*Real.exp (σ/8*t)) := by
      ac_rfl
    _ = _ := by rw [hex]; ac_rfl

end SigmaModel.Nominal
