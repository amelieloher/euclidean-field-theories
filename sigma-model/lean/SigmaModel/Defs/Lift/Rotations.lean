module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Loc.Action

/-!
# Rotation coefficients and the conditional defect

e.lift.error, L3849–L3862, and x.s1011.products, L4138 and L4328–L4332.
The columns use `Bg.RotPlane`. The rotation arrays represent actual tangent fields
by `Bg.planeGenerator` and, for form pairings, `FormCalc.oneArr`.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

universe u v

noncomputable section

/-- A single site and plane of a rotation array. -/
abbrev LiftLabel (X : Type u) (n : ℕ) := X × Bg.RotPlane n

/-- Pair-configured matrix from output to input rotation labels. -/
abbrev LiftKernel (X : Type u) (Y : Type v) (n : ℕ) :=
  Config X n → Config Y n → Matrix (LiftLabel X n) (LiftLabel Y n) ℝ

/-- The rotation at a fixed site given its plane coefficients. -/
def liftGenerator {X : Type u} {n : ℕ} (A : LiftLabel X n → ℝ) (x : X) :
    Amb n →L[ℝ] Amb n :=
  ∑ τ : Bg.RotPlane n, A (x, τ) • Bg.planeGenerator τ

/-- Coordinate of a skew endomorphism in the labelled plane. -/
def liftPlaneCoord {n : ℕ} (τ : Bg.RotPlane n) (A : Amb n →L[ℝ] Amb n) : ℝ :=
  Bg.spinMatrix A τ.1.2 τ.1.1

/-- Lift a scalar prediction to the rotation coefficients in every plane. -/
def liftPlaneKernel {X : Type u} {Y : Type v} {n : ℕ} (P : X → Y → ℝ) :
    Matrix (LiftLabel X n) (LiftLabel Y n) ℝ :=
  open Classical in
  Matrix.of fun x Y => if x.2 = Y.2 then P x.1 Y.1 else 0

/-- The joint velocity of a fixed output array (L3858). -/
def liftVelocity {X : Type u} {Y : Type v} [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (A : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) :
    (X → Amb n) × (Y → Amb n) :=
  (fun x => liftGenerator (U q V *ᵥ A) x (q x), fun y => liftGenerator A y (V y))

/-- One site rotation derivative of a function on sphere inputs. -/
def liftBasisDeriv {X : Type u} {n : ℕ} (α : LiftLabel X n)
    (F : Config X n → ℝ) (q : Config X n) : ℝ :=
  locWordDeriv [(α.1, Bg.planeGenerator α.2)] F q

/-- Negative product-area divergence of a rotation field with density proportional
to `exp (-D)`. Formula L3860 uses the input potential at fixed output. -/
def liftDiv {X : Type u} [Fintype X] {n : ℕ} (D : Config X n → ℝ)
    (B : Config X n → LiftLabel X n → ℝ) (q : Config X n) : ℝ :=
  ∑ α, (B q α * liftBasisDeriv α D q - liftBasisDeriv α (fun v => B v α) q)

/-- Joint negative divergence for `exp (-D(q,V))`; A is fixed during differentiation. -/
def liftJointDiv {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {n : ℕ}
    (D : Config X n → Config Y n → ℝ) (U : LiftKernel X Y n)
    (A : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) : ℝ :=
  liftDiv (fun v => D v V) (fun v => U v V *ᵥ A) q +
    ∑ α, A α * liftBasisDeriv α (D q) V

namespace TorusChain

variable (X : TorusChain) {n : ℕ}

/-- The negative log of the reverse density, as a sum of the two actions and the block cost. -/
def liftReverseAction (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  X.locAction g b β i q - Real.log (X.locTransition g b i q V) - X.locAction g b β (i + 1) V

/-- The defect Z of L3859–L3862. Both partial derivatives treat A as fixed. -/
def liftError (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (A : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  liftJointDiv (X.liftReverseAction g b β i) U A q V

/-- Copy to descendants in each coordinate plane. -/
def liftCopy (g : ℕ → StepGrid) (i m : ℕ) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + m)) n) ℝ :=
  open Classical in
  liftPlaneKernel fun x Y => if X.liftAncestor g i m x = Y then 1 else 0

/-- Products P(i,i+m) of supplied one-step lifts on a fixed history. -/
def liftProduct
    (U : ∀ i, Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + 1)) n) ℝ)
    (i : ℕ) : (m : ℕ) → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + m)) n) ℝ
  | 0 => open Classical in 1
  | m + 1 => liftProduct U i m * U (i + m)

end TorusChain

/-- Lift both labels, with the ordered-pair convention of `Bg.WedgePushForward`. -/
def liftTensor {X : Type u} {Y : Type v} [Fintype Y]
    (U : Matrix X Y ℝ) (C : Matrix Y Y ℝ) : Matrix X X ℝ :=
  U * C * Uᵀ

end
end SigmaModel
