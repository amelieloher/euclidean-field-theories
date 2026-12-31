module

public import SigmaModel.Statements.Step.LowExpansionAssembly

/-! The deterministic noise field on the calm event in LowExpansionParts (L2026, L2036). -/

public section

namespace SigmaModel.LowExpansionAux

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem calm_noise_norm (X : StepOn ℝ n G G') (B : Finset G') {K : ℝ}
    (hK : 1 ≤ K) (hp : 0 ≤ X.p) (Z : X.free B ∅ × Fin n → ℝ)
    (hZ : Z ∈ X.calm B K) (x : G) : ‖X.noiseField B Z x‖ ≤ X.p := by
  classical
  unfold StepOn.noiseField
  split
  · rename_i hx
    have hz := hZ ⟨x, hx⟩
    have hsq : ‖(WithLp.toLp 2 fun i => Z (⟨x, hx⟩, i) : Amb n)‖ ^ 2 =
        ∑ i, Z (⟨x, hx⟩, i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    rw [← hsq] at hz
    exact (sq_le_sq₀ (norm_nonneg _) hp).mp (hz.trans (div_le_self (sq_nonneg _) hK))
  · simpa using hp

theorem noiseField_zero_outside (X : StepOn ℝ n G G') (B : Finset G')
    (Z : X.free B ∅ × Fin n → ℝ) (x : G) (hx : x ∉ X.free B ∅) :
    X.noiseField B Z x = 0 := by
  simp [StepOn.noiseField, hx]

end SigmaModel.LowExpansionAux
