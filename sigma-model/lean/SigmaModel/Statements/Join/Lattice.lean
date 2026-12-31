module

public import SigmaModel.Defs.Join.Lattice

/-!
# l.del.join/lattice, L4 (P2:L4088–4089, L4370–4372)
Used at P2:L4530 for i < k, including i = 0, and hence at P2:L6308–6312.
Uniform for arbitrary microscopic configurations with a common exterior.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- A local microscopic join, for the plane or square tori of side at least
2R+3, at every translate. The same bound works for any Q containing the path
box; in particular it is the increment of torusEnergy when Q is the whole
torus. β is arbitrary positive and multiplies the normalized excess α.
The paper's b at the recovered microscopic level equals β. -/
def JoinLattice.Stmt : Prop :=
  ∀ (l₀ : ℕ) (α : ℝ), 0 < α →
    ∃ (R : ℕ) (length : ℝ), l₀ < R ∧ 0 ≤ length ∧
      ∀ p : ℕ, JoinFits p R → ∀ o : Site p p,
        ∀ Q : Finset (Site p p), ball o R ⊆ Q →
        ∀ q q' : Config (Site p p) 3, (∀ x ∉ ball o l₀, q x = q' x) →
          JoinPath Q (ball o R) q q' length
            (max (energyOn 1 Q q) (energyOn 1 Q q') + α)

end SigmaModel
