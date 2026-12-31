import YMFlowBridge.Statements.Group

/-!
# Proof of T0d

`toEl` keeps the matrix (`mat_toEl`), so OpenAI's `price` is `1 - Re tr V / (n+2)`, the Core's `rho`; OpenAI's `chord` is nonnegative with square `2 price`
(`Gauge.chord_price`), so it is `√(2 ρ)`, the Core's `absSU`.
-/

namespace Bridge.T0d

theorem proof : T0d.Stmt := fun n V => by
  have hp : (G n).price (toEl V) = YMFlow.rho V := by
    simp only [YM.Gauge.price, mat_toEl, YMFlow.rho]
    rfl
  refine ⟨hp, ?_⟩
  have h2 := (G n).chord_price (toEl V)
  have h0 := (G n).chord_nonneg (toEl V)
  rw [hp] at h2
  rw [YMFlow.absSU, ← h2, Real.sqrt_sq h0]

end Bridge.T0d
