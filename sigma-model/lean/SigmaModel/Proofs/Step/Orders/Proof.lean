module

public import SigmaModel.Proofs.Step.Orders.ExponentOrders
public import SigmaModel.Proofs.Step.Orders.ConnectedOrders
public import SigmaModel.Proofs.Step.Exact.Exact

/-! FormalOrders, the order identities and degree bounds at L1949–L1960. -/

public section

namespace SigmaModel

theorem FormalOrders.proof : FormalOrders.Stmt := by
  intro 𝒞 g O sym κ C ε ε' hO n a σ N hσ hBox X X' _ _ T T' hT
  let I := formalInput n 𝒞.c₀ sym g O a T T'
  have hj : FormalOrders.ExactJets I :=
    FormalOrders.adapted_jets FormalExact.proof hO n a T T' hT
  have ho : ∀ Y, FormalOrders.Starts 4 (I.exponentAt Y) := FormalOrders.exponent_starts hj
  intro J Y
  exact ⟨ho Y, FormalOrders.low_orders I ho Y⟩

end SigmaModel
