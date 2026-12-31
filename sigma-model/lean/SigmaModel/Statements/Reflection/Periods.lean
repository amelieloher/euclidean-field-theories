module

public import Mathlib.Data.Sym.Sym2
public import SigmaModel.Defs.Reflection.Periods

/-!
# x.s16.periods (L199–L208, L6642–L6652; uses L6944, L7110 and L7174–L7185)

`periodPartition` and `periodLaw` share the finite quotient presentation.
The rectangle instances are `periodPartition_reduceSite`, `periodLaw_reduceSite`
and `quotientPeriod_rectangle`. Basis shear uses equality of the period subgroups
from `Bg.LatticeBasis`; a square symmetry transports the subgroup and the bonds.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- L199–L208: the positive-direction labels enumerate the unoriented bonds
without duplicates or loops for legal periods. The homomorphism need only present
the quotient; all geometric comparisons are conditions on its kernel. -/
def LegalPeriodBonds.Stmt : Prop :=
  ∀ {G : Type*} [AddCommGroup G] (π : Bg.Lattice →+ G), LegalPeriods π.ker →
    Function.Injective (fun p : G × Fin 2 =>
      s(p.1, p.1 + π (Bg.latticeStep p.2))) ∧
    ∀ (x : G) (i : Fin 2), x + π (Bg.latticeStep i) ≠ x

/-- L200: the allowed rectangular periods have no short periods in the quotient kernel. -/
def RectangleLegalPeriods.Stmt : Prop :=
  ∀ t w : ℕ, 3 ≤ t → 3 ≤ w → LegalPeriods (Bg.reduceSite t w).ker

/-- L6644: a nonsingular matrix gives a finite quotient of the correct size.
Changing a column basis uses `Bg.LatticeBasis` directly. -/
def PeriodMatrixIndex.Stmt : Prop :=
  ∀ D : Matrix (Fin 2) (Fin 2) ℤ, D.det ≠ 0 →
    Finite (Bg.Lattice ⧸ Bg.periodLattice D) ∧
    Nat.card (Bg.Lattice ⧸ Bg.periodLattice D) = D.det.natAbs

/-- L204–L208, L6644 and L7108: the real weight is continuous on the compact
finite product. Its integral is finite and positive, and normalization gives a law.
No condition on the presentation is needed. -/
def PeriodNormalisation.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (β : ℝ) {G : Type*} [AddCommGroup G] [Fintype G],
    ∀ (π : Bg.Lattice →+ G),
      Integrable (fun q => Real.exp (-periodEnergy π β q)) (productUnif G n) ∧
      0 < periodPartition π n β ∧ IsProbabilityMeasure (periodLaw π n β)

/-- L6944, L7110 and L7295. A signed permutation of the two basis steps
transports the partition function and the Gibbs law. Reversing a bond reindexes
its base point and uses symmetry of its squared spin difference. The periods need not be legal. -/
def PeriodSquareSymmetry.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (β : ℝ) (Γ : AddSubgroup Bg.Lattice)
    [Finite (Bg.Lattice ⧸ Γ)] (e : Bg.Lattice ≃+ Bg.Lattice)
    (σ : Equiv.Perm (Fin 2)),
    (∀ i, e (Bg.latticeStep i) = Bg.latticeStep (σ i) ∨
      e (Bg.latticeStep i) = -Bg.latticeStep (σ i)) →
    let Γ' := Γ.map e.toAddMonoidHom
    let E := QuotientAddGroup.congr Γ Γ' e rfl
    let _ : Finite (Bg.Lattice ⧸ Γ') := Finite.of_injective E.symm E.symm.injective
    quotientPartition Γ' n β = quotientPartition Γ n β ∧
    Measure.map (MeasurableEquiv.piCongrLeft (fun _ => Sph n) E.toEquiv)
      (quotientLaw Γ n β) = quotientLaw Γ' n β

end SigmaModel
