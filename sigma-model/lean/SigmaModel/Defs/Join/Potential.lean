module

public import SigmaModel.Defs.Join.Lattice
public import SigmaModel.Defs.Join.Variation

/-!
# B, L2, L3, weighted potential (replacement for P2:L4158–4171)
The initial energy is evaluated on the same finite bond set as the current
energy; the pointwise weights are given as functions of remaining time.
-/

@[expose] public section

namespace SigmaModel

/-- The time-dependent potential used in L2 and L3, before regularization.
The first term uses an offset I; lam is the inverse energy allowance. -/
noncomputable def joinPotential {p : ℕ} (Q : Finset (Site p p)) (c : Sph 3)
    (q v : Config (Site p p) 3) (lam I T : ℝ)
    (μ : Site p p → ℝ → ℝ) : ℝ :=
  lam * (energyOn 1 Q v - energyOn 1 Q q + I) +
    ∑ x ∈ Q, μ x T * Real.sqrt (joinDefect c (v x))

end SigmaModel
