module

public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail

/-! Scalar absorption of the Taylor and displacement bounds (L2038–L2061). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

def rotationPrefactor (C K : ℝ) : ℝ :=
  9*((Nat.factorial 8 : ℝ)*9+3)*(C*K)^18000050

theorem rotation_tail_budget (X : StepData) {K J C : ℝ} {s m : ℕ}
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hX : X.IsLarge s J) (hJ : 1000*K ≤ J)
    (hs : 4 ≤ s) (hm : 162000450 ≤ m) {r : ℕ} (hr : r ≤ 6) :
    9*((Nat.factorial 8:ℝ)*(9*(C*K*X.big^9)^18000050*X.eps^r)+
      (X.eps^2)⁻¹*(3*Real.exp (-K⁻¹*(X.M/1000))*K)*(C*K*X.big^9)^18000050) ≤
      rotationPrefactor C K * X.eps^r * X.big^m := by
  obtain ⟨he,he1,he2,_⟩ := eps_properties X hX.normal.strength
  have hB := exponential_tail_absorb X hX hK hJ hs
  have hR : 0 ≤ (C*K*X.big^9)^18000050 := by positivity [hX.normal.big]
  have hb : (X.eps^2)⁻¹ = X.b := by rw [he2,inv_inv]
  have ht : (X.eps^2)⁻¹*(3*Real.exp (-K⁻¹*(X.M/1000))*K) ≤ 3*X.eps^r := by
    rw [hb]
    calc
      _ = 3*(K*Real.exp (-K⁻¹*(X.M/1000))*X.b) := by ring
      _ ≤ 3*X.eps^6 := mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he.le he1 hr) (by norm_num)
  calc
    _ ≤ 9*((Nat.factorial 8:ℝ)*(9*(C*K*X.big^9)^18000050*X.eps^r)+
      (3*X.eps^r)*(C*K*X.big^9)^18000050) := by gcongr
    _ = rotationPrefactor C K * X.eps^r * X.big^162000450 := by
      unfold rotationPrefactor
      rw [mul_pow,← pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX.normal.big hm)
      (by unfold rotationPrefactor; positivity)

theorem formal_tail_budget (X : StepData) {D : ℝ} {m : ℕ} (hD : 1 ≤ D)
    (hX : X.IsNormal) (hm : 108000 ≤ m) :
    72*D^12000*X.big^108000*X.eps^6 ≤ 72*D^12000*X.eps^6*X.big^m := by
  calc
    _ = 72*D^12000*X.eps^6*X.big^108000 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX.big hm)
      (by positivity [(eps_properties X hX.strength).1.le])

end SigmaModel.LowExpansionAux
