module

public import SigmaModel.Defs.Screen.Analytic

/-!
# Divergence of the screening commutator
x.s1415.commform and e.scr.bracket, L6024–L6032.
-/

@[expose] public section

namespace SigmaModel

open FormCalc Bg

/-- The finite basis identities at L6029–L6032. The two orders of each third coordinate
give the factor 2 in the Casimir sum. Both identities use the metric of L370. -/
def ScreenPlaneCommutators.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a ∈ planes n,
    let A := planeGen a.1 a.2
    (∀ b ∈ planes n,
      let B := planeGen b.1 b.2
      (∑ b' ∈ planes n,
        let C := planeGen b'.1 b'.2
        ((A.transpose * screenComm B C).trace / 2) • C) = screenComm A B) ∧
    (∑ b ∈ planes n, ∑ b' ∈ planes n,
      let C := screenComm (planeGen b.1 b.2) (planeGen b'.1 b'.2)
      ((A.transpose * C).trace / 2) • C) = (2 * ((n : ℝ) - 2)) • A

/-- e.scr.bracket, product rule at L6029. Uses Bg.WedgeDivergence.Stmt,
Bg.WedgeBracket.Stmt and FormCalc.RotationDivergence.Stmt. At coincident labels the field bracket
is the negative of the matrix commutator. Polynomial spin fields are bounded and smooth. -/
def ScreenRotationWedgeDivergence.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (β : ℝ)
    (c : ι → ι → ℝ) (g : ι → Amb n), 3 ≤ n → (∀ x y, c x y = c y x) →
    ∀ (x y : ι) (b b' : Fin n × Fin n), b ∈ planes n → b' ∈ planes n →
    let B := planeGen b.1 b.2
    let B' := planeGen b'.1 b'.2
    let ν := expLaw (pairPotential β c g)
    let S := fun z A (q : Config ι n) =>
      rotScore (𝕜 := ℝ) β c g (fun i => if i = z then 1 else 0) A (ambient q)
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (cls ν (screenRotationWedge x y B B'))
      (oneCls ℝ ν fun q z =>
        (if z = y then S x B q • rotField B' q z else 0) -
        (if z = x then S y B' q • rotField B q z else 0) +
        (if x = y ∧ z = x then rotField (screenComm B B') q z else 0))

/-- e.scr.bracket, L6030–L6032, used at L6061. Uses ScreenPlaneCommutators.Stmt and
ScreenRotationWedgeDivergence.Stmt. A symmetric profile with unit diagonal suffices.
The scores include exterior bonds. Finite smooth sums are in the stated L² classes. -/
def ScreenBracket.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (β : ℝ)
    (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ι → ℝ) (a : Fin n × Fin n),
    3 ≤ n → 0 < β → (∀ x y, c x y = c y x) → (∀ x, f x x = 1) →
    (∀ x y, f x y = f y x) → a ∈ planes n →
    let A := planeGen a.1 a.2
    let ν := expLaw (pairPotential β c g)
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (cls ν (screenCommForm f A))
      (oneCls ℝ ν fun q x => ((n : ℝ) - 2) • rotField A q x + screenCommScore β c g f A q x)

end SigmaModel
