module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! The scalar budgets in `SpinAuxPotentialBound.Stmt`, L3326. -/

public section

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore

theorem sum_budget {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) (AK AP AR AC AJ : E → ℝ)
    (M CK CP CR CC CJ A C_L K₁ σ g : ℝ) (h : ℕ)
    (hM : 1 ≤ M) (hCK : 1 ≤ CK) (hCP : 1 ≤ CP) (hCR : 1 ≤ CR)
    (hCC : 1 ≤ CC) (hCJ : 1 ≤ CJ) (hA : 1 ≤ A)
    (hCL : 0 < C_L) (hK₁ : 0 < K₁) (hσ : 1 ≤ σ) (hg : 0 < g) (hg₁ : g ≤ 1)
    (N₀ N₁ : ℝ) (hN₀ : 0 ≤ N₀) (_hN₁ : 0 ≤ N₁)
    (hc₀ : N₀ ≤ M * σ ^ 20) (hc₁ : N₁ ≤ M * σ ^ 20)
    (jK : JetAt 4 AK p (N₀ ^ 2 * CK * g ^ 2 * (2 * σ ^ 20) ^ 4))
    (jP : JetAt 4 AP p (N₀ * CP * C_L * g ^ 2 * (2 * σ ^ 20) ^ 6))
    (jR : JetAt 4 AR p (N₀ * CR * (K₁ * g ^ 6 * σ ^ h) * σ ^ 128))
    (jC : JetAt 4 AC p (g ^ 2 * (2 * σ ^ 20) ^ 4 * (N₁ * (24 * CC * A ^ 4))))
    (jJ : JetAt 4 AJ p ((1 / 2 : ℝ) * (N₀ * ((2 * g * σ ^ 20) ^ 2 * (24 * CJ * A ^ 4))))) :
    let B := M ^ 2 * CK * 16 + M * CP * C_L * 64 + M * CR * K₁ +
      M * (24 * CC * A ^ 4) * 16 + M * (24 * CJ * A ^ 4) * 4
    JetAt 4 (fun p => AK p + AP p + AR p + AC p + AJ p) p
      ((1 + B) * g ^ 2 * σ ^ (h + 148)) := by
  intro B
  have hA₀ := zero_le_one.trans hA
  have hM₀ := zero_le_one.trans hM
  have hCK₀ := zero_le_one.trans hCK
  have hCP₀ := zero_le_one.trans hCP
  have hCR₀ := zero_le_one.trans hCR
  have hCC₀ := zero_le_one.trans hCC
  have hCJ₀ := zero_le_one.trans hCJ
  have hσ₀ := zero_le_one.trans hσ
  let d := h + 148
  have grow {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ d) :
      c * g ^ 2 * σ ^ k ≤ c * g ^ 2 * σ ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ hk) (by positivity)
  have J₁ : JetAt 4 AK p (M ^ 2 * CK * 16 * g ^ 2 * σ ^ d) := by
    refine jK.mono ?_
    calc
      _ ≤ (M * σ ^ 20) ^ 2 * CK * g ^ 2 * (2 * σ ^ 20) ^ 4 := by gcongr
      _ = M ^ 2 * CK * 16 * g ^ 2 * σ ^ 120 := by ring
      _ ≤ _ := grow (by positivity) (by dsimp [d]; omega)
  have J₂ : JetAt 4 AP p (M * CP * C_L * 64 * g ^ 2 * σ ^ d) := by
    refine jP.mono ?_
    calc
      _ ≤ (M * σ ^ 20) * CP * C_L * g ^ 2 * (2 * σ ^ 20) ^ 6 := by gcongr
      _ = M * CP * C_L * 64 * g ^ 2 * σ ^ 140 := by ring
      _ ≤ _ := grow (by positivity) (by dsimp [d]; omega)
  have J₃ : JetAt 4 AR p (M * CR * K₁ * g ^ 2 * σ ^ d) := by
    refine jR.mono ?_
    have hg₂ : g ^ 6 ≤ g ^ 2 := pow_le_pow_of_le_one hg.le hg₁ (by decide)
    calc
      _ ≤ (M * σ ^ 20) * CR * (K₁ * g ^ 2 * σ ^ h) * σ ^ 128 := by gcongr
      _ = _ := by dsimp [d]; rw [pow_add σ h 148]; ring
  have J₄ : JetAt 4 AC p (M * (24 * CC * A ^ 4) * 16 * g ^ 2 * σ ^ d) := by
    refine jC.mono ?_
    calc
      _ ≤ g ^ 2 * (2 * σ ^ 20) ^ 4 * ((M * σ ^ 20) * (24 * CC * A ^ 4)) := by gcongr
      _ = M * (24 * CC * A ^ 4) * 16 * g ^ 2 * σ ^ 100 := by ring
      _ ≤ _ := grow (by positivity) (by dsimp [d]; omega)
  have J₅ : JetAt 4 AJ p (M * (24 * CJ * A ^ 4) * 4 * g ^ 2 * σ ^ d) := by
    refine jJ.mono ?_
    calc
      _ ≤ N₀ * ((2 * g * σ ^ 20) ^ 2 * (24 * CJ * A ^ 4)) :=
        mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ (M * σ ^ 20) * ((2 * g * σ ^ 20) ^ 2 * (24 * CJ * A ^ 4)) := by gcongr
      _ = M * (24 * CJ * A ^ 4) * 4 * g ^ 2 * σ ^ 60 := by ring
      _ ≤ _ := grow (by positivity) (by dsimp [d]; omega)
  refine ((((J₁.add J₂).add J₃).add J₄).add J₅).mono ?_
  change _ ≤ (1 + B) * g ^ 2 * σ ^ d
  have he : M ^ 2 * CK * 16 * g ^ 2 * σ ^ d + M * CP * C_L * 64 * g ^ 2 * σ ^ d +
      M * CR * K₁ * g ^ 2 * σ ^ d + M * (24 * CC * A ^ 4) * 16 * g ^ 2 * σ ^ d +
      M * (24 * CJ * A ^ 4) * 4 * g ^ 2 * σ ^ d = B * g ^ 2 * σ ^ d := by
    dsimp [B]
    ring
  rw [he]
  gcongr
  linarith

end SigmaModel.SpinAuxPotential
