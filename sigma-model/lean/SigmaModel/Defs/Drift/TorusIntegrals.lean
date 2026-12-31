module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Defs.Obs.Law
public import SigmaModel.Defs.Drift.Expansion

/-!
# x.s67.torus-integrals, L2181–2201 and L2458–2472

One formal energy on any finite quotient. The same five coefficient families
are used before the masks, and `StepGrid.observe` supplies the normalized draw.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix

namespace SigmaModel

noncomputable section

/-- The unmasked energy of L2182–2185. Finite quotients use the fold of the
kinetic form and the same lifted arguments for the polynomial terms. -/
def driftFormalEnergy {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool))
    (κ : Lattice → ℝ) (a : PolyCoef) (q : Config X n) (t : ℝ) : ℝ :=
  let K := foldKernel T.lift T.proj (convKer κ)
  (∑ x, ∑ y, K x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2 +
    ∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) *
      ∑ o : X, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        a p.1 p.2 r * polyTermOn sym r (toPlane (T.lift o)) (T.extend q)

/-- Partition integrand with an invariant alignment cutoff. -/
def driftPartitionWeight {n : ℕ} {X : Type}
    (U : Config X n → ℝ → ℝ) (χ : Config X n → ℝ) (t : ℝ) (q : Config X n) : ℝ :=
  χ q * Real.exp (-U q t / t)

/-- The quantity Z in L2458. -/
def driftPartition {n : ℕ} {X : Type} [Fintype X]
    (U : Config X n → ℝ → ℝ) (χ : Config X n → ℝ) (t : ℝ) : ℝ :=
  ∫ q, driftPartitionWeight U χ t q ∂productUnif X n

/-- The quantity I in L2195. On the support in L2199 the selector is one,
so the integral equals the one using only the normalized mean. -/
def driftObservedPartition {n : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] (g : StepGrid) (T : Periods X) (T' : Periods Y)
    (U : Config X n → ℝ → ℝ) (χ : Config X n → ℝ) (t : ℝ)
    (V : Config Y n) : ℝ :=
  g.observe T T' t⁻¹ (driftPartitionWeight U χ t) V

/-- A distance to alignment, in counting norm. -/
def driftAlignmentSq {n : ℕ} {X : Type} [Fintype X] (q : Config X n) : ℝ :=
  ⨅ e : Sph n, ∑ x, ‖(q x : Amb n) - (e : Amb n)‖ ^ 2

/-- The conditions imposed on the alignment cutoff in L2193–2199. Smoothness
of the cutoff follows from a smooth ambient extension. Coercivity is along
the support and is at inverse coupling zero. -/
def IsDriftCutoff {n : ℕ} {X : Type} [Fintype X]
    (U : Config X n → ℝ → ℝ) (χ : Config X n → ℝ) : Prop :=
  (∃ f : (X → Amb n) → ℝ, ContDiff ℝ ∞ f ∧
    ∀ q, χ q = f (fun x => (q x : Amb n))) ∧
  (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
  (∀ g q, χ (rotConfig g q) = χ q) ∧
  (∃ r : ℝ, 0 < r ∧ ∀ q, driftAlignmentSq q < r → χ q = 1) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ q, χ q ≠ 0 → c * driftAlignmentSq q ≤ U q 0

end

end SigmaModel
