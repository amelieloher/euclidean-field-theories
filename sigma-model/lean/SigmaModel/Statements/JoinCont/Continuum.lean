module

public import SigmaModel.Defs.JoinCont.Path

/-!
# l.del.join, Statement C (C5 and referee C5)
P2:L4074–4089, L4500–4519. Radius and jump count precede the required jump ratio,
the pair and its derivative bounds. The finite paths for the compact templates of D3
supply positive minimum scales and uniform speeds.
-/

@[expose] public section

namespace SigmaModel

/-- Continuum joining with arbitrarily small excess, using the prescribed profiles.
The local energy bound on all unit disks is supplied by D1 (P2:L4461–4474). -/
def JoinContinuum.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ →
  ∀ l₀ G α : ℝ, 0 ≤ l₀ → 1 ≤ G → 0 < α →
    ∃ (R : ℝ) (N : ℕ), l₀ + 1 < R ∧
    ∀ Dmin : ℝ, 1 ≤ Dmin →
    ∀ v w : JoinContField, JoinContRegular R v → JoinContRegular R w →
      JoinContDensityBound R G v → JoinContDensityBound R G w →
      Set.EqOn v w (joinContDisk l₀)ᶜ →
      ∃ n ≤ N, JoinContChain ψ Dmin R (Metric.ball 0 R)
        (max (joinContEnergy v (joinContDisk R)) (joinContEnergy w (joinContDisk R)) + α)
        n v w

end SigmaModel
