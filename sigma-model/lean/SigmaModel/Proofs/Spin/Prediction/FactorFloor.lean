module

public import SigmaModel.Statements.Spin.Prediction

/-! Uniform factor floor used at L3533. -/

public section

namespace SigmaModel.SpinPredictionBounds

theorem factor_floor {lam V T g v : ℝ} (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hv : v ≤ V)
    (hsmall : (lam*V/2 + T + 1)*g ≤ 1/5) :
    4/5 ≤ 1 - lam*g^2*v/2 - T*g^4 := by
  have hsq : g^2 ≤ g := by nlinarith [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have hfour : g^4 ≤ g := by
    have h₂ := mul_nonneg (sq_nonneg g) (sub_nonneg.mpr (hsq.trans hg₁))
    nlinarith only [h₂, hsq]
  have h₁ : lam*g^2*v/2 ≤ lam*g^2*V/2 := by gcongr
  have h₂ : lam*g^2*V/2 ≤ lam*g*V/2 := by gcongr
  have h₃ := mul_le_mul_of_nonneg_left hfour hT
  linarith only [h₁,h₂,h₃,hsmall,hg]

theorem smallness_constants {lam V T Cs H : ℝ}
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hT : 0 ≤ T) (hCs : 0 < Cs) (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ≥ 0, g ≤ ε →
      g ≤ 1 ∧ 2*Cs*H*g ≤ 1 ∧ (lam*V/2 + T + 1)*g ≤ 1/5 := by
  let ε := min 1 (min (1/(2*Cs*H+1)) (1/(5*(lam*V/2+T+1))))
  refine ⟨ε, by dsimp [ε]; positivity, fun g hg h => ?_⟩
  have h₁ := h.trans (min_le_left _ _)
  have h₂ := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ := h.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨h₁, ?_, ?_⟩
  · have H := (le_div_iff₀ (show 0 < 2*Cs*H+1 by positivity)).1 h₂
    linarith
  · have H := (le_div_iff₀ (show 0 < 5*(lam*V/2+T+1) by positivity)).1 h₃
    linarith

end SigmaModel.SpinPredictionBounds

