module

public import SigmaModel.Defs.Lift.One

/-!
# Arrays along the history

x.s1011.products, L4138 and L4328–L4332; e.lift.gradient (L4153–L4157);
p.lift.product (L4240–L4289). A history evaluated at a step supplies both spin inputs.
The products and copies act on the existing rotation labels.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

universe u

noncomputable section

/-- Group all coordinate-plane amplitudes at one site with Euclidean norm. -/
def liftAtSite {X : Type u} {n : ℕ} (A : LiftLabel X n → ℝ) (x : X) :
    EuclideanSpace ℝ (Bg.RotPlane n) :=
  WithLp.toLp 2 fun τ => A (x, τ)

/-- Pointwise coefficients of simultaneous conjugation by an orthogonal map. -/
def liftConj {X : Type u} {n : ℕ} (G : Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : LiftLabel X n → ℝ) (α : LiftLabel X n) : ℝ :=
  liftPlaneCoord α.2 (G.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((liftGenerator A α.1).comp G.symm.toContinuousLinearEquiv.toContinuousLinearMap))

/-- The action of one level's field on a scalar on both levels, at fixed A. -/
def liftAlong {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (A : LiftLabel Y n → ℝ) (F : Config X n → Config Y n → ℝ)
    (q : Config X n) (V : Config Y n) : ℝ :=
  (∑ α, (U q V *ᵥ A) α * liftBasisDeriv α (fun q' => F q' V) q) +
    ∑ α, A α * liftBasisDeriv α (F q) V

namespace TorusChain

variable (X : TorusChain) {n J L : ℕ} [NeZero L]

/-- Evaluate the one-step kernel on the two spin levels. Only levels i < J are used. -/
def liftHistoryStep (D : ℕ → LiftStepData n L) (q : X.LocHistory J n) (i : ℕ) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + 1)) n) ℝ :=
  if hi : i < J then
    let j : Fin J := ⟨i, hi⟩
    (D i).kernel X i (q j.castSucc) (q j.succ)
  else 0

/-- Product of the explicit kernels between levels i and i+m of a history. -/
def liftHistoryProduct (D : ℕ → LiftStepData n L) (i m : ℕ) (q : X.LocHistory J n) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + m)) n) ℝ :=
  X.liftProduct (X.liftHistoryStep D q) i m

/-- The defect evaluated on a future array, held fixed while forming each derivative. -/
def liftHistoryError (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (i : Fin J) (A : X.LocHistory J n → LiftLabel (X.Grp (i.val + 1)) n → ℝ)
    (q : X.LocHistory J n) : ℝ :=
  X.liftError g b β i ((D i).kernel X i) (A q) (q i.castSucc) (q i.succ)

/-- Copy the first step and then apply the later lift, on the same labels as the full product. -/
def liftTailCopy (g : ℕ → StepGrid)
    (U : ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j + 1)) n) ℝ)
    (i m : ℕ) : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + (m + 1))) n) ℝ :=
  let h : i + (m + 1) = (i + 1) + m := by omega
  (X.liftCopy g i 1 * X.liftProduct U (i + 1) m).submatrix id
    (cast (congrArg (fun j => LiftLabel (X.Grp j) n) h))

end TorusChain

/-- A tensor power on ordered tuples of labels. For degree two an alternating
array pairs with the usual factor one half, on both sides of the estimate. -/
def liftDegreeKernel {X : Type u} {Y : Type*} (h : ℕ) (U : X → Y → ℝ) :
    (Fin h → X) → (Fin h → Y) → ℝ :=
  fun x y => ∏ j, U (x j) (y j)
end
end SigmaModel
