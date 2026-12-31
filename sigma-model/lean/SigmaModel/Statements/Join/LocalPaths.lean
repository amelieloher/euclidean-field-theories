module

public import SigmaModel.Defs.Join.Lattice

/-!
# L2, L3 (replacement for P2:L4094–4125, L4158–4368)
Local paths with uniform time bounds. Energy is evaluated on any containing
finite set Q, so endpoints and paths can be compared using a common energy.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- L2. All choices of radius and length precede the spins, direction, period
and desired decrease. Use ν ≤ α/4. Ring supports are strictly inside b. -/
def JoinRingOrRelease.Stmt : Prop :=
  ∀ (a : ℕ) (α : ℝ), 2 ≤ a → 0 < α → α ≤ 1 →
    ∃ (b : ℕ) (length : ℝ), a < b ∧ 0 ≤ length ∧
      ∀ p : ℕ, JoinFits p b → ∀ o : Site p p,
        ∀ Q : Finset (Site p p), ball o b ⊆ Q →
        ∀ (q : Config (Site p p) 3) (c : Sph 3) (ν : ℝ), 0 < ν → ν ≤ α / 4 →
        ∃ v : Config (Site p p) 3,
          JoinPath Q (joinAnnulus o a b) q v length (energyOn 1 Q q + α) ∧
          (energyOn 1 Q v ≤ energyOn 1 Q q - ν ∨
            ∃ r : ℕ, a < r ∧ r < b ∧ ∀ x ∈ joinRing o r, v x = c)

/-- L3. The radius bound b is given first; a finite maximum of the individual
lengths gives one bound for every positive r ≤ b. Boundary bonds are included.
The field is constant on the ring, and the path fixes the ring itself. -/
def JoinConstantBoundary.Stmt : Prop :=
  ∀ (b : ℕ) (α : ℝ), 0 < α →
    ∃ length : ℝ, 0 ≤ length ∧
      ∀ (r : ℕ), 1 ≤ r → r ≤ b →
      ∀ p : ℕ, JoinFits p b → ∀ o : Site p p,
        ∀ Q : Finset (Site p p), ball o b ⊆ Q →
        ∀ (q : Config (Site p p) 3) (c : Sph 3),
          (∀ x ∈ joinRing o r, q x = c) →
          ∃ v : Config (Site p p) 3,
            JoinPath Q (ball o (r - 1)) q v length (energyOn 1 Q q + α) ∧
            ∀ x ∈ ball o r, v x = c

end SigmaModel
