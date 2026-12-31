module

public import SigmaModel.Statements.JoinCont.Isolation
public import SigmaModel.Statements.JoinCont.Polar

/-! # C5 (P2:L4158–4171, L4500–4519)
Path calculus for common exteriors, the crude join, and the finite iteration
of disjoint annular releases. The release size is δ/4 for stage tolerance δ.
-/

@[expose] public section

namespace SigmaModel

/-- Elementary continuous path operations, including widening the support/cap. -/
def JoinContHomotopyCalculus.Stmt : Prop :=
  ∀ R S H v w p, JoinContHomotopy R S H v w p →
    JoinContRegular R w ∧ joinContEnergy w (joinContDisk R) ≤ H ∧ Set.EqOn w v Sᶜ ∧
    JoinContHomotopy R S H w v (fun t => p (1 - t)) ∧
    ∀ S' H', S ⊆ S' → H ≤ H' → JoinContHomotopy R S' H' v w p

/-- C5 concatenation of two homotopies with common support and height (P2:L4156–4160). -/
def JoinContHomotopyTrans.Stmt : Prop :=
  ∀ R S H u v w p q, JoinContHomotopy R S H u v p → JoinContHomotopy R S H v w q →
    ∃ p', JoinContHomotopy R S H u w p'

/-- Extend a chain through its fixed exterior for Del (P2:L4500–4519).
The start field is regular on the larger buffer, and the added energy is its exterior energy. -/
def JoinContChainExtend.Stmt : Prop :=
  ∀ ψ D R R' S H n v w, R ≤ R' → S ⊆ Metric.ball 0 R → JoinContRegular R' v →
    JoinContChain ψ D R S H n v w →
    JoinContChain ψ D R' S
      (H + joinContEnergy v (joinContDisk R') - joinContEnergy v (joinContDisk R)) n v w

/-- Copy one exterior deformation to a pair which agrees outside the inner disk.
The pointwise additive difference of the ambient maps gives a C² gluing;
energy increments agree on the annulus. -/
def JoinContAnnulusTransfer.Stmt : Prop :=
  ∀ R l a b H : ℝ, 0 ≤ l → l < a → a < b → b < R →
    ∀ v v' w p, JoinContRegular R v' → Set.EqOn v v' (joinContDisk l)ᶜ →
    JoinContHomotopy R (joinContAnnulus a b) H v w p →
    ∃ w' p', JoinContHomotopy R (joinContAnnulus a b)
      (H - joinContEnergy v (joinContDisk R) + joinContEnergy v' (joinContDisk R))
      v' w' p' ∧
      Set.EqOn w w' (joinContDisk l)ᶜ ∧
      joinContEnergy w' (joinContDisk R) - joinContEnergy v' (joinContDisk R) =
        joinContEnergy w (joinContDisk R) - joinContEnergy v (joinContDisk R)

/-- Local crude join from the crude ring and two interior contractions with
tolerance one. F and the outer radius precede the maps and the jump ratio. -/
def JoinContCrudeJoin.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ l G : ℝ, 0 ≤ l → 1 ≤ G →
    ∃ b F : ℝ, l + 1 < b ∧ 0 < F ∧ ∀ R : ℝ, b < R →
    ∀ Dmin : ℝ, 1 ≤ Dmin → ∀ v w : JoinContField,
      JoinContRegular R v → JoinContRegular R w →
      JoinContDensityBound b G v → JoinContDensityBound b G w →
      Set.EqOn v w (joinContDisk l)ᶜ →
      ∃ n : ℕ, JoinContChain ψ Dmin R (Metric.ball 0 b)
        (max (joinContEnergy v (joinContDisk R)) (joinContEnergy w (joinContDisk R)) + F)
        n v w ∧
        4 * Real.pi * n ≤ joinContEnergy v (joinContDisk R) +
          joinContEnergy w (joinContDisk R) + 2 * F

/-- Finite repetition of C2. Every stage is computed on the original common
exterior; supports are separated by a buffer wider than the unit-disk test.
If a ring succeeds, only its stage is used. Otherwise all releases are used. -/
def JoinContExteriorStages.Stmt : Prop :=
  ∀ l a G δ : ℝ, 0 ≤ l → l + 1 < a → 1 ≤ G → 0 < δ → δ ≤ 1 →
    ∀ m : ℕ, ∃ R : ℝ, a + 1 < R ∧
      ∀ v w : JoinContField, JoinContRegular R v → JoinContRegular R w →
      JoinContDensityBound R G v → JoinContDensityBound R G w →
      Set.EqOn v w (joinContDisk l)ᶜ →
      ∀ c : Sph 3, ∃ (v' w' : JoinContField) (p p' : ℝ → JoinContField),
        JoinContHomotopy R (joinContAnnulus a R)
          (joinContEnergy v (joinContDisk R) + δ) v v' p ∧
        JoinContHomotopy R (joinContAnnulus a R)
          (joinContEnergy w (joinContDisk R) + δ) w w' p' ∧
        Set.EqOn v' w' (joinContDisk l)ᶜ ∧
        ((∃ r, a < r ∧ r < R ∧ JoinContCollar v' r c ∧ JoinContCollar w' r c) ∨
          (joinContEnergy v' (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) -
            m * (δ / 4) ∧
          joinContEnergy w' (joinContDisk R) ≤ joinContEnergy w (joinContDisk R) -
            m * (δ / 4)))

/-- Unit disk estimates inside b transfer through an exterior path at radius
a>b+1. This also records the support inclusions needed in C5. -/
def JoinContExteriorDensity.Stmt : Prop :=
  ∀ R a b G H : ℝ, 0 ≤ b → b + 1 < a → a < R →
    ∀ v w p, JoinContDensityBound R G v →
    JoinContHomotopy R (joinContAnnulus a R) H v w p →
    JoinContDensityBound b G w

end SigmaModel
