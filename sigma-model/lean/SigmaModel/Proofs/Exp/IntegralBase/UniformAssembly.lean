module

public import SigmaModel.Statements.Exp.Scales

/-! Combining the uniform constants for SelectionIntegralBase, L1302–L1311. -/

public section

namespace SigmaModel.IntegralBase

/-- Combining six regular-step estimates with their original constants. The second power
is fixed before selecting the fourth estimate, and the large-step requirement is imposed
after choosing all constants. -/
theorem uniform_assembly {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hLarge : LargeStep.Stmt)
    {Q₁ Q₂ Q₃ Q₅ Q₆ Q : ℕ → ℝ → StepData → Prop}
    {Q₄ : ℕ → ℕ → ℝ → StepData → Prop}
    (h₁ : Uniformly n Cl Q₁) (h₂ : Uniformly n Cl Q₂)
    (h₃ : Uniformly n Cl Q₃) (h₄ : UniformlyForAccuracy n Cl Q₄)
    (h₅ : Uniformly n Cl Q₅) (h₆ : Uniformly n Cl Q₆)
    (power : ℕ → ℕ → ℕ)
    (combine : ∀ m₁ m₂ m₃ m₄ m₅ m₆ L (σ : ℕ → ℕ → ℝ) a W Kc K₁ K₂ K₃ K₄ K₅ K₆,
      2 ≤ L → 1 ≤ W → 1 ≤ Kc → 1 ≤ K₁ → 1 ≤ K₂ → 1 ≤ K₃ → 1 ≤ K₄ → 1 ≤ K₅ → 1 ≤ K₆ →
      ∃ K S : ℝ, 1 ≤ K ∧ 1 ≤ S ∧ ∀ P H k X, X.IsRegular Cl n L σ a W Kc P H k →
        X.IsLarge 1 S → Q₁ m₁ K₁ X → Q₂ m₂ K₂ X → Q₃ m₃ K₃ X → Q₄ m₂ m₄ K₄ X →
          Q₅ m₅ K₅ X → Q₆ m₆ K₆ X → Q (power m₂ m₄) K X) :
    Uniformly n Cl Q := by
  obtain ⟨m₁,L₁,P₁,h₁⟩ := h₁
  obtain ⟨m₂,L₂,P₂,h₂⟩ := h₂
  obtain ⟨m₃,L₃,P₃,h₃⟩ := h₃
  obtain ⟨m₄,L₄,P₄,h₄⟩ := h₄.atAccuracy m₂
  obtain ⟨m₅,L₅,P₅,h₅⟩ := h₅
  obtain ⟨m₆,L₆,P₆,h₆⟩ := h₆
  obtain ⟨P₇,h₇⟩ := hLarge n 1 Cl hn
  let L₀ := max 2 (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆)))))
  let P₀ := max P₇ (max P₁ (max P₂ (max P₃ (max P₄ (max P₅ P₆)))))
  refine ⟨power m₂ m₄,L₀,P₀,?_⟩
  intro L hL σ a
  have ⟨hL₀,hL₁,hL₂,hL₃,hL₄,hL₅,hL₆⟩ : 2 ≤ L ∧ L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧
      L₄ ≤ L ∧ L₅ ≤ L ∧ L₆ ≤ L := by simpa only [L₀,max_le_iff] using hL
  obtain ⟨W₁,hW₁,h₁⟩ := h₁ L hL₁ σ a
  obtain ⟨W₂,hW₂,h₂⟩ := h₂ L hL₂ σ a
  obtain ⟨W₃,hW₃,h₃⟩ := h₃ L hL₃ σ a
  obtain ⟨W₄,hW₄,h₄⟩ := h₄ L hL₄ σ a
  obtain ⟨W₅,hW₅,h₅⟩ := h₅ L hL₅ σ a
  obtain ⟨W₆,hW₆,h₆⟩ := h₆ L hL₆ σ a
  let W₀ := max W₁ (max W₂ (max W₃ (max W₄ (max W₅ W₆))))
  refine ⟨W₀,hW₁.trans (le_max_left _ _),fun W hW => ?_⟩
  have ⟨hW₁',hW₂',hW₃',hW₄',hW₅',hW₆'⟩ :
      W₁ ≤ W ∧ W₂ ≤ W ∧ W₃ ≤ W ∧ W₄ ≤ W ∧ W₅ ≤ W ∧ W₆ ≤ W := by
    simpa only [W₀,max_le_iff] using hW
  obtain ⟨C₁,hC₁,h₁⟩ := h₁ W hW₁'
  obtain ⟨C₂,hC₂,h₂⟩ := h₂ W hW₂'
  obtain ⟨C₃,hC₃,h₃⟩ := h₃ W hW₃'
  obtain ⟨C₄,hC₄,h₄⟩ := h₄ W hW₄'
  obtain ⟨C₅,hC₅,h₅⟩ := h₅ W hW₅'
  obtain ⟨C₆,hC₆,h₆⟩ := h₆ W hW₆'
  let C₀ := max C₁ (max C₂ (max C₃ (max C₄ (max C₅ C₆))))
  refine ⟨C₀,hC₁.trans (le_max_left _ _),fun Kc hKc => ?_⟩
  have ⟨hC₁',hC₂',hC₃',hC₄',hC₅',hC₆'⟩ :
      C₁ ≤ Kc ∧ C₂ ≤ Kc ∧ C₃ ≤ Kc ∧ C₄ ≤ Kc ∧ C₅ ≤ Kc ∧ C₆ ≤ Kc := by
    simpa only [C₀,max_le_iff] using hKc
  obtain ⟨K₁,hK₁,h₁⟩ := h₁ Kc hC₁'
  obtain ⟨K₂,hK₂,h₂⟩ := h₂ Kc hC₂'
  obtain ⟨K₃,hK₃,h₃⟩ := h₃ Kc hC₃'
  obtain ⟨K₄,hK₄,h₄⟩ := h₄ Kc hC₄'
  obtain ⟨K₅,hK₅,h₅⟩ := h₅ Kc hC₅'
  obtain ⟨K₆,hK₆,h₆⟩ := h₆ Kc hC₆'
  obtain ⟨K,S,hK,hS,H⟩ := combine m₁ m₂ m₃ m₄ m₅ m₆ L σ a W Kc K₁ K₂ K₃ K₄ K₅ K₆
    hL₀ (hW₁.trans hW₁') (hC₁.trans hC₁') hK₁ hK₂ hK₃ hK₄ hK₅ hK₆
  refine ⟨K,hK,fun P hP => ?_⟩
  have ⟨hP₇,hP₁,hP₂,hP₃,hP₄,hP₅,hP₆⟩ :
      P₇ ≤ P ∧ P₁ ≤ P ∧ P₂ ≤ P ∧ P₃ ≤ P ∧ P₄ ≤ P ∧ P₅ ≤ P ∧ P₆ ≤ P := by
    simpa only [P₀,max_le_iff] using hP
  obtain ⟨H₁,h₁⟩ := h₁ P hP₁
  obtain ⟨H₂,h₂⟩ := h₂ P hP₂
  obtain ⟨H₃,h₃⟩ := h₃ P hP₃
  obtain ⟨H₄,h₄⟩ := h₄ P hP₄
  obtain ⟨H₅,h₅⟩ := h₅ P hP₅
  obtain ⟨H₆,h₆⟩ := h₆ P hP₆
  obtain ⟨H₇,h₇⟩ := h₇ P hP₇ L hL₀ S hS
  let H₀ := max H₇ (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ H₆)))))
  refine ⟨H₀,fun H' hH k hk X hX => ?_⟩
  have ⟨hH₇,hH₁,hH₂,hH₃,hH₄,hH₅,hH₆⟩ :
      H₇ ≤ H' ∧ H₁ ≤ H' ∧ H₂ ≤ H' ∧ H₃ ≤ H' ∧ H₄ ≤ H' ∧ H₅ ≤ H' ∧ H₆ ≤ H' := by
    simpa only [H₀,max_le_iff] using hH
  exact H P H' k X hX (h₇ H' hH₇ σ a W Kc k hk X hX)
    (h₁ H' hH₁ k hk X hX) (h₂ H' hH₂ k hk X hX) (h₃ H' hH₃ k hk X hX)
    (h₄ H' hH₄ k hk X hX) (h₅ H' hH₅ k hk X hX) (h₆ H' hH₆ k hk X hX)

end SigmaModel.IntegralBase

