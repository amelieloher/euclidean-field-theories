module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# x.grad.local, x.grad.metric, x.grad.cost (P2:L3075–3078, L3301–3310, L3499)
Ambient tangent velocities, signed pair weights and the metric dual.
The unit sublevel definition also includes the zero velocity.
-/

@[expose] public section

namespace SigmaModel.Grad

noncomputable section

def Tangent {X : Type*} {n : ℕ} (q : Config X n) (v : X → Amb n) : Prop :=
  ∀ x, inner ℝ (q x : Amb n) (v x) = 0

def countSq {X : Type*} [Fintype X] {n : ℕ} (v : X → Amb n) : ℝ :=
  ∑ x, ‖v x‖ ^ 2

def rowMass {X : Type*} [Fintype X] (W : Matrix X X ℝ) (x : X) : ℝ :=
  ∑ y, W x y

def edgeVariation {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (v : Site R R → E) (x : Site R R) : ℝ :=
  Real.sqrt (∑ y : Site R R, if siteDist x y = 1 then ‖v y - v x‖ ^ 2 else 0)

def edgeAverage {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (v : Site R R → E) (x : Site R R) : ℝ :=
  ∑ y, Real.exp (-α * siteDist x y) * edgeVariation v y

def area {n : ℕ} (u s : Amb n) : ℝ :=
  ‖u‖ ^ 2 * ‖s‖ ^ 2 - inner ℝ u s ^ 2

def pairForm {X : Type*} [Fintype X] {n : ℕ}
    (W : Matrix X X ℝ) (q : Config X n) (v : X → Amb n) : ℝ :=
  (∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - (q x : Amb n))) / 2

def projectedEdge {R n : ℕ} [NeZero R] (q : Config (Site R R) n)
    (v : Site R R → Amb n) (x : Site R R) : ℝ :=
  ∑ y, if siteDist x y = 1 then ‖Bg.spinProj (q x : Amb n) (v y - v x)‖ ^ 2 else 0

def edgeForm {R n : ℕ} [NeZero R] (q : Config (Site R R) n)
    (v : Site R R → Amb n) : ℝ :=
  ∑ x, projectedEdge q v x

def chordForm {R n : ℕ} [NeZero R] (q : Config (Site R R) n)
    (v : Site R R → Amb n) : ℝ :=
  ∑ x, edgeVariation (Bg.ambientConfig q) x ^ Compact.p * ‖v x‖ ^ 2

def metric {R n : ℕ} [NeZero R] (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (v : Site R R → Amb n) : ℝ :=
  (∑ x, rowMass W x * ‖v x‖ ^ 2) + pairForm W q v +
    Kvel * edgeForm q v + chordForm q v

def dualSet {X : Type*} {n : ℕ} (q : Config X n)
    (M : (X → Amb n) → ℝ) (ξ : (X → Amb n) →ₗ[ℝ] ℝ) : Set ℝ :=
  {a | ∃ v, Tangent q v ∧ M v ≤ 1 ∧ a = (ξ v)^2}

def dualSq {X : Type*} {n : ℕ} (q : Config X n)
    (M : (X → Amb n) → ℝ) (ξ : (X → Amb n) →ₗ[ℝ] ℝ) : ℝ :=
  sSup (dualSet q M ξ)

def derivative {X : Type*} [Fintype X] {n : ℕ} (f : Config X n → ℝ)
    (q : Config X n) : (X → Amb n) →L[ℝ] ℝ :=
  fderiv ℝ (Compact.normalizedExtension f) (Bg.ambientConfig q)

def siteDerivativeSq {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (f : Config X n → ℝ) (q : Config X n) (x : X) : ℝ :=
  ∑ j : Fin n, (derivative f q (Pi.single x (Bg.spinProj (q x : Amb n)
    (EuclideanSpace.single j 1)))) ^ 2

end
end SigmaModel.Grad
