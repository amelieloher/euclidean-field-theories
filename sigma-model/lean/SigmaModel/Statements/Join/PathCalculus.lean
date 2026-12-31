module

public import SigmaModel.Defs.Join.Lattice

/-!
# L4, path and local energy bookkeeping (P2:L4070–4074, L4156–4160,
L4370–4372). Paths may be padded by waiting. The two exterior paths transfer
with exactly the same energy increment, including the bonds at the boundary.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- Elementary composition and padding of the path relation. -/
def JoinPathCalculus.Stmt : Prop :=
  ∀ (p : ℕ) (Q P : Finset (Site p p)) (q v w : Config (Site p p) 3)
      (l m h h' : ℝ),
    (JoinPath Q P q v l h → JoinPath Q P v q l h) ∧
    (JoinPath Q P q v l h → JoinPath Q P v w m h →
      JoinPath Q P q w (l + m) h) ∧
    (JoinPath Q P q v l h → l ≤ m → h ≤ h' →
      ∀ P' : Finset (Site p p), P ⊆ P' → JoinPath Q P' q v m h')

/-- Box nesting for the shared plane and torus box definition. -/
def JoinBoxGeometry.Stmt : Prop :=
  ∀ p : ℕ, ∀ o : Site p p, ∀ r s : ℕ, r ≤ s →
    ball o r ⊆ ball o s

/-- L2–L4, simultaneous shortest arcs for finitely many spins. The bond
oscillation costs at most twice the geodesic displacement per affected bond,
and at most two regardless of displacement. Handles antipodal pairs. -/
def JoinShortArcs.Stmt : Prop :=
  ∀ (p : ℕ) (Q P : Finset (Site p p)), (p = 0 ∨ 3 ≤ p) → P ⊆ Q →
    ∀ (q q' : Config (Site p p) 3) (d : ℝ), 0 ≤ d →
      (∀ x ∉ P, q x = q' x) →
      (∀ x ∈ P, InnerProductGeometry.angle (q x : Amb 3) (q' x : Amb 3) ≤ d) →
      JoinPath Q P q q' d (energyOn 1 Q q + 8 * P.card * min 1 d)

/-- L4, crude interior path by simultaneous shortest sitewise arcs, including
antipodal spins. At most four incident bonds per changed site, each ≤ 2. -/
def JoinCrudePath.Stmt : Prop :=
  ∀ (l p : ℕ), JoinFits p l → ∀ o : Site p p,
    ∀ Q : Finset (Site p p), ball o l ⊆ Q →
    ∀ q q' : Config (Site p p) 3, (∀ x ∉ ball o l, q x = q' x) →
      JoinPath Q (ball o l) q q' Real.pi
        (max (energyOn 1 Q q) (energyOn 1 Q q') + 8 * (2 * (l : ℝ) + 1) ^ 2)

/-- L4, transferring an exterior path to another field with the same exterior.
The strict gap l < a leaves an untouched neighbouring layer. The final fields
agree off the original difference box. -/
def JoinAnnulusTransfer.Stmt : Prop :=
  ∀ (l a b p : ℕ), l < a → a < b → JoinFits p b → ∀ o : Site p p,
    ∀ Q : Finset (Site p p), ball o b ⊆ Q →
    ∀ (q q' v : Config (Site p p) 3) (length δ : ℝ),
      (∀ x ∉ ball o l, q x = q' x) →
      JoinPath Q (joinAnnulus o a b) q v length (energyOn 1 Q q + δ) →
      ∃ v' : Config (Site p p) 3,
        JoinPath Q (joinAnnulus o a b) q' v' length (energyOn 1 Q q' + δ) ∧
        (∀ x ∉ ball o l, v x = v' x) ∧
        energyOn 1 Q v' - energyOn 1 Q q' = energyOn 1 Q v - energyOn 1 Q q

end SigmaModel
