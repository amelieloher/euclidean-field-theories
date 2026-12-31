module

public import SigmaModel.Defs.Compact.Law
public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Pred.Matrix

/-!
# x.grad.weights, x.grad.product
P2:L3194–3213, L3467–3474. Both grids share the trace of the reference chain.
The positive multiplier and the diagonal recursion are read after trace control.
-/

@[expose] public section

namespace SigmaModel.Grad

open Compact
open scoped Matrix

noncomputable section

def pushWeight {X Y : Type*} [Fintype X] (L : ℕ)
    (P : Matrix X Y ℝ) (W : Matrix X X ℝ) : Matrix Y Y ℝ :=
  (L : ℝ)⁻¹ ^ 2 • (P.transpose * W * P)

def traceMean {X : Type*} [Fintype X] [DecidableEq X]
    (W C : Matrix X X ℝ) : ℝ :=
  (∑ x, (W * C) x x) / Fintype.card X

def sigma (g : Grid) (W C : Matrix g.X g.X ℝ) (Y : g.Y) : ℝ :=
  (g.L : ℝ)⁻¹ ^ 2 * ∑ x ∈ g.block Y,
    (-rowMass W x * C x x + (∑ y, W x y * (C x x + C y y - 2 * C x y)) / 2)

def lambda (n : ℕ) (b c : ℝ) : ℝ := 1 - ((n : ℝ) - 2) * c / b

def correctedWeight (g : Grid) (n : ℕ) (b c : ℝ)
    (P : Matrix g.X g.Y ℝ) (W C : Matrix g.X g.X ℝ) : Matrix g.Y g.Y ℝ :=
  let W₀ := pushWeight g.L P W
  W₀ + Matrix.diagonal (fun Y => ((n : ℝ) - 2) / (b * lambda n b c) *
    max 0 (sigma g W C Y + c * rowMass W₀ Y))

abbrev WeightTower (s : Schedule) (ref : Bool) :=
  ∀ i : Fin (s.J + 1), Matrix (s.LevelSite ref i) (s.LevelSite ref i) ℝ

abbrev IncomingTower (s : Schedule) (h : s.Valid) (ref : Bool) :=
  ∀ i : Fin s.J, Incoming (s.grid h ref i) s.n

def referenceWeights (s : Schedule) (h : s.Valid) (φ : ℝ → ℝ)
    (I : IncomingTower s h true) : WeightTower s true := by
  classical
  exact Fin.induction 1 (fun i W => pushWeight s.L ((s.grid h true i).P φ (I i).K) W)

def referenceTrace (s : Schedule) (h : s.Valid) (φ : ℝ → ℝ)
    (I : IncomingTower s h true) (i : Fin s.J) : ℝ :=
  letI := s.levelNeZero h true i.castSucc
  traceMean (referenceWeights s h φ I i.castSucc) ((s.grid h true i).C φ (I i).K)

def irregularWeights (s : Schedule) (h : s.Valid) (φ : ℝ → ℝ)
    (b : ℤ → ℝ) (I : IncomingTower s h false) (Ibar : IncomingTower s h true) :
    WeightTower s false := by
  classical
  exact Fin.induction 1 (fun i W => correctedWeight (s.grid h false i) s.n
    (b i.val) (referenceTrace s h φ Ibar i) ((s.grid h false i).P φ (I i).K)
    W ((s.grid h false i).C φ (I i).K))

def multiplier (n L : ℕ) (b c E : ℝ) : ℝ :=
  (L : ℝ)^2 * (lambda n b c + E * b ^ (-(5/4 : ℝ)))

def multiplierProduct (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, A j

/-- Literal plane recursion with absolute convergence established in the
weight theorem. P2:L3228,L3236. -/
def planeWeightPush (L : ℕ) (P W : Lattice → Lattice → ℝ) :=
  fun Y Z => (L : ℝ)⁻¹^2 * kerMul (kerMul (kerT P) W) P Y Z

def referencePlaneWeights (s : Schedule) (h : s.Valid) (φ : ℝ → ℝ)
    (C : Fin s.J → Lattice → Lattice → ℝ) :
    Fin (s.J+1) → Lattice → Lattice → ℝ :=
  Fin.induction kerOne (fun i W => planeWeightPush s.L ((s.grid h true i).liftP φ (C i)) W)

def irregularPlaneWeights (s : Schedule) (h : s.Valid) (φ : ℝ → ℝ)
    (b : ℤ → ℝ) (I : IncomingTower s h false) (Ibar : IncomingTower s h true)
    (C : Fin s.J → Lattice → Lattice → ℝ) :
    Fin (s.J+1) → Lattice → Lattice → ℝ := by
  classical
  exact Fin.induction kerOne (fun i W =>
    let g := s.grid h false i
    let Wf : Matrix g.X g.X ℝ := irregularWeights s h φ b I Ibar i.castSucc
    let D : Matrix g.Y g.Y ℝ := fun Y Z =>
      irregularWeights s h φ b I Ibar i.succ Y Z -
        pushWeight s.L (g.P φ (I i).K) Wf Y Z
    fun Y Z => planeWeightPush s.L (g.liftP φ (C i)) W Y Z +
      if Y = Z then
        D ((Periods.square g.coarse g.coarse).proj Y)
          ((Periods.square g.coarse g.coarse).proj Y) else 0)

end
end SigmaModel.Grad
