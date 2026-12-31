module

public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth

/-! Expansion of copied alternating coefficients in microscopic site pairs, L4876–L4898. -/

public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n R : ℕ} [NeZero R]
local notation "G" => Site R R
local notation "Ω" => Config G n

/-- The wedge of two fixed rotations with a coefficient for each ordered pair of sites. -/
@[expose] noncomputable def orderedPairField (A B : Matrix (Fin n) (Fin n) ℝ)
    (f : G → G → Ω → ℝ) (η : Ω) (I : Idx G n 2) : ℝ :=
  f (I 0).1 (I 1).1 η * rotField A η (I 0).1 (I 0).2 * rotField B η (I 1).1 (I 1).2 -
  f (I 1).1 (I 0).1 η * rotField A η (I 1).1 (I 1).2 * rotField B η (I 0).1 (I 0).2

omit [NeZero R] in
open Classical in
private theorem generator_copy_col {S : Type} [Fintype S] (owner : G → S)
    (α : LiftLabel S n) (x : G) :
    liftGenerator (liftPlaneKernel (fun x y => if owner x = y then 1 else 0) *ᵥ
      @Pi.single (LiftLabel S n) (fun _ => ℝ) _ (Classical.decEq _) α 1) x =
      if owner x = α.1 then Bg.planeGenerator α.2 else 0 := by
  classical
  let : DecidableEq (LiftLabel S n) := Classical.decEq _
  unfold liftGenerator
  rw [Matrix.mulVec_single_one, Finset.sum_eq_single α.2]
  · by_cases he : owner x = α.1 <;> simp [liftPlaneKernel, he]
    ext v j
    simp
  · intro τ _ hτ
    simp [liftPlaneKernel, hτ]
    ext v j
    simp
  · simp

open Classical in
/-- The action of two copies is a finite sum over the two rotation planes.
The two signs from the convention for plane generators cancel in the wedge. -/
theorem copyAction_eq {S : Type} [Fintype S] (owner : G → S)
    (F : LiftLabel S n → LiftLabel S n → ℝ) (η : Ω) (I : Idx G n 2) :
    costTwoAction (liftPlaneKernel (fun x y => if owner x = y then 1 else 0))
        (Matrix.of F) η I =
      (∑ τ : Bg.RotPlane n, ∑ σ : Bg.RotPlane n,
        orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2)
          (fun x y _ => F (owner x, τ) (owner y, σ)) η I) / 2 := by
  classical
  let X (α : LiftLabel S n) (z : G × Fin n) :=
    if owner z.1 = α.1 then rotField (planeGen α.2.1.1 α.2.1.2) η z.1 z.2 else 0
  have hgen (α : LiftLabel S n) (z : G × Fin n) :
      liftGenerator (liftPlaneKernel (fun x y => if owner x = y then 1 else 0) *ᵥ
        @Pi.single (LiftLabel S n) (fun _ => ℝ) _ (Classical.decEq _) α 1)
          z.1 (η z.1) z.2 = -X α z := by
    rw [generator_copy_col]
    unfold X
    split <;> simp_all [rotField, FormCalc.Cost.planeGen_eq_neg]
  unfold costTwoAction rotWedge
  change (∑ α : LiftLabel S n, ∑ α' : LiftLabel S n, F α α' * _) / 2 = _
  congr 1
  calc
    _ = ∑ α : LiftLabel S n, ∑ α' : LiftLabel S n, F α α' *
        (X α (I 0) * X α' (I 1) - X α (I 1) * X α' (I 0)) := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro α' _
      congr 1
      unfold wedgeArr Bg.wedgeCoeffs
      dsimp only
      exact (congrArg₂ (fun a b : ℝ => a - b)
        (congrArg₂ (fun a b : ℝ => a * b) (hgen α (I 0)) (hgen α' (I 1)))
        (congrArg₂ (fun a b : ℝ => a * b) (hgen α (I 1)) (hgen α' (I 0)))).trans
        (show (-X α (I 0)) * (-X α' (I 1)) - (-X α (I 1)) * (-X α' (I 0)) =
          X α (I 0) * X α' (I 1) - X α (I 1) * X α' (I 0) by ring)
    _ = _ := by
      have hs (z w : G × Fin n) :
          (∑ α : LiftLabel S n, ∑ α' : LiftLabel S n, F α α' * (X α z * X α' w)) =
          ∑ τ : Bg.RotPlane n, ∑ σ : Bg.RotPlane n,
            F (owner z.1, τ) (owner w.1, σ) *
              (rotField (planeGen τ.1.1 τ.1.2) η z.1 z.2 *
                rotField (planeGen σ.1.1 σ.1.2) η w.1 w.2) := by
        simp only [Fintype.sum_prod_type, X, mul_ite, ite_mul, zero_mul, mul_zero]
        simp
      simp only [mul_sub, Finset.sum_sub_distrib, hs, orderedPairField, mul_assoc]

end SigmaModel.CostLabelTwo


