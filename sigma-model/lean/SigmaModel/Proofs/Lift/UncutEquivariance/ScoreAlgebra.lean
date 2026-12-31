module

public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Proofs.Lift.UncutEquivariance.Prediction
public import SigmaModel.Proofs.Loc.Score.Chart

/-! Joint score identities from common rotations, L4005–L4006 and L4014. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype X] in
theorem generator_pred (P : X → Y → ℝ) (B : LiftLabel Y n → ℝ) (x : X) :
    liftGenerator (liftPlaneKernel P *ᵥ B) x = ∑ y, P x y • liftGenerator B y := by
  unfold liftGenerator
  calc
    _ = ∑ τ : RotPlane n, ∑ y : Y, P x y • (B (y, τ) • planeGenerator τ) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [plane_mulVec]
      let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (planeGenerator τ)
      change L (∑ y, P x y * B (y, τ)) = _
      rw [map_sum]
      simp [L, mul_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum]

omit [Fintype X] in
theorem prediction_conj (r : Amb n ≃ₗᵢ[ℝ] Amb n) (P : X → Y → ℝ)
    (B : LiftLabel Y n → ℝ) :
    liftPlaneKernel P *ᵥ liftConj r B = liftConj r (liftPlaneKernel P *ᵥ B) := by
  funext x
  rw [plane_mulVec]
  change (∑ y, P x.1 y * liftConj r B (y, x.2)) =
    r (liftGenerator (liftPlaneKernel P *ᵥ B) x.1
      (r.symm (EuclideanSpace.single x.2.val.1 1))) x.2.val.2
  rw [generator_pred]
  change _ = (EuclideanSpace.proj x.2.val.2)
    (r ((∑ y, P x.1 y • liftGenerator B y) (r.symm (EuclideanSpace.single x.2.val.1 1))))
  simp [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
    liftConj, liftPlaneCoord, spinMatrix]

theorem jointDiv_const (S : Config X n → Config Y n → ℝ)
    (P : X → Y → ℝ) (B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) :
    liftJointDiv S (fun _ _ => liftPlaneKernel P) B q V =
      (∑ a, (liftPlaneKernel P *ᵥ B) a * liftBasisDeriv a (fun v => S v V) q) +
      ∑ a, B a * liftBasisDeriv a (S q) V := by
  unfold liftJointDiv liftDiv
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h : liftBasisDeriv a (fun _ : Config X n => (liftPlaneKernel P *ᵥ B) a) q = 0 := by
    apply LocScore.wordDeriv_singleton
    exact hasDerivAt_const _ _
  rw [h, sub_zero]

theorem jointDiv_sum [DecidableEq (LiftLabel Y n)] (S : Config X n → Config Y n → ℝ)
    (P : X → Y → ℝ) (B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) :
    liftJointDiv S (fun _ _ => liftPlaneKernel P) B q V =
      ∑ a, B a * liftJointDiv S (fun _ _ => liftPlaneKernel P) (Pi.single a 1) q V := by
  classical
  simp only [jointDiv_const, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Pi.single_apply, mul_ite]
    ring
  · simp [Pi.single_apply, ite_mul]

end SigmaModel.LiftUncut
