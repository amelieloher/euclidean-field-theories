module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets

/-! Deterministic comparison of the two physical factors with the retained
window polynomials, LowWindowRetainedBound, L2036–L2038. -/

public section

namespace SigmaModel.WindowRetained

variable {G : Type} [AddCommGroup G] {n r : ℕ} {T : Periods G}
  {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- The Taylor, displacement, numerator-head and leg-window errors combine
with the fourth-order high part to approximate the leading exponent. -/
theorem calm_combine (W₀ W₁ Fc F F₆ P₆ P₄ : Config G n → ℝ)
    (A₆ B₆ H₆ L₆ A₄ P₄₆ S₂ : ℝ)
    (hA : T.SmoothLe r u o E (fun V => W₀ V + W₁ V - Fc V) A₆)
    (hB : T.SmoothLe r u o E (fun V => F V - Fc V) B₆)
    (hH : T.SmoothLe r u o E (fun V => F V - F₆ V) H₆)
    (hL : T.SmoothLe r u o E (fun V => F₆ V - P₆ V) L₆)
    (hW₁ : T.SmoothLe r u o E W₁ A₄)
    (hP : T.SmoothLe r u o E (fun V => P₆ V - P₄ V) P₄₆)
    (hS : T.SmoothLe r u o E P₄ S₂) :
    let e₆ := A₆+B₆+H₆+L₆
    let e₄ := e₆+P₄₆+A₄
    T.SmoothLe r u o E (fun V => W₀ V+W₁ V-P₆ V) e₆ ∧
    T.SmoothLe r u o E (fun V => W₀ V-P₄ V) e₄ ∧
    T.SmoothLe r u o E W₀ (e₄+S₂) := by
  intro e₆ e₄
  have h₆ := ((smoothLe_sub hA hB).add hH).add hL
  have he₆ : (fun V => W₀ V+W₁ V-P₆ V) =
      (((fun V => W₀ V+W₁ V-Fc V-(F V-Fc V)) + (fun V => F V-F₆ V)) +
        (fun V => F₆ V-P₆ V)) := by
    funext V
    simp only [Pi.add_apply]
    ring
  have h₆' : T.SmoothLe r u o E (fun V => W₀ V+W₁ V-P₆ V) e₆ := by
    rw [he₆]
    exact h₆
  have h₄ := smoothLe_sub (h₆'.add hP) hW₁
  have he₄ : (fun V => W₀ V-P₄ V) =
      fun V => (W₀ V+W₁ V-P₆ V)+(P₆ V-P₄ V)-W₁ V := by
    funext V
    ring
  have h₄' : T.SmoothLe r u o E (fun V => W₀ V-P₄ V) e₄ := by
    rw [he₄]
    exact h₄
  have h₂ := h₄'.add hS
  have he₂ : (fun V => W₀ V-P₄ V) + P₄ = W₀ := by
    funext V
    simp
  rw [he₂] at h₂
  exact ⟨h₆',h₄',h₂⟩

end SigmaModel.WindowRetained
