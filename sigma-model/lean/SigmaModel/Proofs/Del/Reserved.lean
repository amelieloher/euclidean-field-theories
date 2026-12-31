module

public import SigmaModel.Defs.Del.Chain

/-! The reserved bond penalty of valid rules is positive from the chord ε on, P2:L1477–1480. -/

public section

namespace SigmaModel

theorem Del.Rules.Valid.reserved {n L : ℕ} {r : Del.Rules n L} (h : r.Valid) :
    ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u := by
  unfold Del.Rules.Valid at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end SigmaModel
