module

public import YMFlow.Statements.TheoremA

/-!
# Theorem A from the Core's statement

`theoremA_of_core`: `CoreTheoremA` and a construction with tolerance `1/4` for every `N ≥ 2` give
`TheoremA`, with `b` the block factor of the construction and `L₁ = L₀ b^j`.
-/

public section

noncomputable section

namespace YMFlow

/-- `CoreTheoremA` and a construction with tolerance `1/4` for every `N ≥ 2` give Theorem A, with
`b` the block factor of the construction and `L₁ = L₀ b^j`. -/
theorem theoremA_of_core (hA : CoreTheoremA)
    (hK : ∀ N : ℕ, 2 ≤ N → Nonempty (Construction N (1 / 4))) : TheoremA := by
  intro N hN
  obtain ⟨K⟩ := hK N hN
  obtain ⟨δ, hδ, j, c, hc, βbar, hβ⟩ := hA N K
  have hb : 0 < K.b := by have := K.three_le_b; omega
  let b : ℕ+ := ⟨K.b, hb⟩
  let L₁ : ℕ+ := ⟨K.L₀ * K.b ^ j, Nat.mul_pos K.L₀_pos (Nat.pow_pos hb)⟩
  refine ⟨b, L₁, K.three_le_b, K.b_odd, Dvd.dvd.mul_right K.four_dvd_L₀ _, δ, hδ, c, hc,
    max βbar 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun β hβ' => ?_⟩
  obtain ⟨M, h1, h2, h3⟩ := hβ β (le_trans (le_max_left _ _) hβ')
  have hside : L₁ * b ^ M = K.sideA j M := PNat.eq (by simp [L₁, b, Construction.sideA])
  exact ⟨M, h1, h2, fun μ hμ => h3 μ (hside ▸ hμ)⟩

end YMFlow
