module

public import SigmaModel.Proofs.Pin.RotationSource.Setup

/-! The single-rotation source in `PinRotationSourceAffine`, L4402–L4405,
L4428–L4434 and L4495–L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftSource
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

def verticalModel (_H : SourceData D e a B E M) (α : CoarseLabel D)
    (ρ : RotPlane n) : AffineModel (Arg D) :=
  localAffine D (verticalMultiplier α.2 ρ) e (selectCoarse D α.1)

theorem vertical_model_budget (α : CoarseLabel D) (ρ : RotPlane n) :
    (verticalModel H α ρ).budget (weight D a (Sum.inr α.1)) ≤ H.localB := by
  have h := localAffine_budget D (verticalMultiplier α.2 ρ) e M H.multiplier.one
    (fun u v hu hv => H.multiplier.vertical e u v hu hv _ _)
    (selectCoarse D α.1) (weight D a (Sum.inr α.1)) (fun _ => Real.exp_nonneg _) 1 le_rfl
    (fun k => by
      change Real.exp (a * sourceDist (liftAux L D.strength) D.grid 0
        (Sum.inr α.1) (Sum.inr α.1)) ≤ 1
      rw [sourceDist_self, mul_zero, Real.exp_zero])
  simpa [verticalModel, SourceData.localBound] using h

theorem vertical_model_error (α : CoarseLabel D) (ρ : RotPlane n)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    |FormCalc.verticalPart ((D.commonRead e p).2 α.1) (spinMatrix (planeGenerator α.2))
        ρ.1.2 ρ.1.1 - (verticalModel H α ρ).eval H.g (args D p)| ≤ H.T^3*H.g^2 := by
  have hh := H.local_error (verticalMultiplier α.2 ρ)
    (fun u v hu hv => H.multiplier.vertical e u v hu hv _ _)
    (selectCoarse D α.1) p hp
  rw [localScalar_eq] at hh
  have he : (WithLp.toLp 2 (fun j : Fin n => (H.g • (args D p ∘
      selectCoarse D α.1)) (Sum.inl j)) : Amb n) =
      H.g • LiftFlat.coordinatesAt p.1 α.1 := by
    ext j
    simp [args, selectCoarse, LiftFlat.coordinatesAt]
  rw [he, verticalMultiplier, ← H.box.output_read e p hp] at hh
  exact hh

def singleModel (α : CoarseLabel D) (x : FineLabel D) : AffineModel (Arg D) :=
  AffineModel.sum Finset.univ (fun ρ : RotPlane n =>
    (H.kernel.affine x (α.1,ρ)).mul (verticalModel H α ρ))

theorem single_budget (α : CoarseLabel D) (x : FineLabel D) :
    (singleModel H α x).budget (weight D a (Sum.inr α.1)) ≤
      ((Fintype.card (RotPlane n) : ℝ)*2*B*H.localB) *
        Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) := by
  let w := weight D a (Sum.inr α.1)
  let K := 2*B*Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1))
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  refine (AffineModel.sum_budget _ _ hw).trans ?_
  calc
    _ ≤ ∑ _ : RotPlane n, K*H.localB := Finset.sum_le_sum fun ρ _ =>
      ((H.kernel.affine x (α.1,ρ)).mul_budget _ hw).trans
        (mul_le_mul (H.kernel.affine_budget x (α.1,ρ)) (vertical_model_budget H α ρ)
          ((verticalModel H α ρ).nonneg hw) (by positivity [H.bound]))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [K]; ring

theorem single_error (α : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 (.inl α) x -
      (singleModel H α x).eval H.g (args D p)| ≤ 24*H.T^7*H.g^2 := by
  rw [single_source]
  unfold singleModel
  refine (AffineModel.sum_error _ _ _ _ _ (fun _ => 24*H.T^6*H.g^2) (fun ρ _ => ?_)).trans ?_
  · apply H.product_error _ _ _ _ p hp
    · exact H.kernel_unweighted x (α.1,ρ)
    · exact H.local_unweighted _ (fun u v hu hv => H.multiplier.vertical e u v hu hv _ _) _
    · exact H.kernel_error x (α.1,ρ) p hp
    · have hnon : 0 ≤ H.T^3*H.g^2 := by positivity [H.T_bounds.1]
      exact (vertical_model_error H α ρ p hp).trans (by linarith only [hnon])
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ H.T*(24*H.T^6*H.g^2) :=
        mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.2.1 (by positivity [H.T_bounds.1])
      _ = _ := by ring

theorem single_constant (α : CoarseLabel D) (x : FineLabel D) :
    (singleModel H α x).constTerm = (D.chartPrediction (fun _ => e) (fun _ => e) *ᵥ
      pinVertical (fun _ => e) (pinBasis α)) x := by
  have hh := single_source D.chartPrediction (fun _ => e) (fun _ => e) α x
  change (singleModel H α x).constTerm = pinSource D.chartPrediction
    (fun _ => e) (fun _ => e) (.inl α) x
  rw [hh]
  simp only [singleModel, AffineModel.sum, AffineModel.mul, KernelModel.affine,
    verticalModel, localAffine, localConst, verticalMultiplier, LiftFlatProof.graphPoint]
  have hzero : spinProj (e : Amb n) 0 = 0 := by simp [spinProj]
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, Real.sqrt_one, one_smul, add_zero]
  rfl

end

end SigmaModel.PinRotationSource
