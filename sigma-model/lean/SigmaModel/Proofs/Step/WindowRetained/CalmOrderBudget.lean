module

public import SigmaModel.Proofs.Step.WindowRetained.CalmCombine
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! The scalar budgets after all calm-event replacements,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open LowExpansionAux

/-- The four sixth-order errors and two fourth-order errors preserve the
coupling powers under the finite cumulant comparison. -/
theorem calm_order_budget {G : Type} [AddCommGroup G] {n r : ℕ} {T : Periods G}
    {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    (W₀ W₁ Fc F F₆ P₆ P₄ : Config G n → ℝ) (R g : ℝ)
    (hR : 0 ≤ R) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hA : T.SmoothLe r u o E (fun V => W₀ V+W₁ V-Fc V) (R*g^6))
    (hB : T.SmoothLe r u o E (fun V => F V-Fc V) (R*g^6))
    (hH : T.SmoothLe r u o E (fun V => F V-F₆ V) (R*g^6))
    (hL : T.SmoothLe r u o E (fun V => F₆ V-P₆ V) (R*g^6))
    (hW₁ : T.SmoothLe r u o E W₁ (R*g^4))
    (hP : T.SmoothLe r u o E (fun V => P₆ V-P₄ V) (R*g^4))
    (hS : T.SmoothLe r u o E P₄ (R*g^2)) :
    T.SmoothLe r u o E (fun V => W₀ V+W₁ V-P₆ V) (4*R*g^6) ∧
    T.SmoothLe r u o E (fun V => W₀ V-P₄ V) (6*R*g^4) ∧
    T.SmoothLe r u o E W₀ (7*R*g^2) := by
  obtain ⟨h₆,h₄,h₂⟩ := calm_combine W₀ W₁ Fc F F₆ P₆ P₄ _ _ _ _ _ _ _
    hA hB hH hL hW₁ hP hS
  have h64 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg hg₁
    (by decide : 4 ≤ 6)) hR
  have h42 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg hg₁
    (by decide : 2 ≤ 4)) hR
  exact ⟨smoothLe_mono_real h₆ (by ring_nf; rfl),
    smoothLe_mono_real h₄ (by linarith [h64]),
    smoothLe_mono_real h₂ (by linarith [h64,h42])⟩

end SigmaModel.WindowRetained
