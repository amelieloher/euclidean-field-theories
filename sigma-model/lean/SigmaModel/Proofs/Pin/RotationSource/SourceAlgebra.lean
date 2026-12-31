module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative

/-! Rotation coefficient algebra for the two sources (L4400–L4405, L4428). -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open scoped Matrix
open Bg

noncomputable section

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem basis_mulVec (U : Matrix I J ℝ) (a : J) (x : I) :
    (U *ᵥ pinBasis a) x = U x a := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
  · simp [pinBasis]
  · intro j _ hj
    simp [pinBasis, Pi.single_eq_of_ne hj]
  · simp

open Classical in
omit [Fintype I] in
theorem generator_basis (a : LiftLabel I n) (x : I) :
    liftGenerator (pinBasis a) x = if x = a.1 then planeGenerator a.2 else 0 := by
  classical
  rcases a with ⟨y,τ⟩
  by_cases h : x = y
  · subst x
    simp only [ite_true, liftGenerator, pinBasis]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro ρ _ hρ
      simp [hρ]
      ext v j
      simp
    · simp
  · simp only [h, liftGenerator, pinBasis]
    exact Finset.sum_eq_zero fun ρ _ => by
      simp [h]
      ext v j
      simp

open Classical in
omit [Fintype I] in
/-- The vertical source array vanishes away from the outgoing site. -/
theorem vertical_basis_apply (V : Config I n) (a b : LiftLabel I n) :
    pinVertical V (pinBasis a) b =
      if b.1 = a.1 then
        FormCalc.verticalPart (V b.1) (spinMatrix (planeGenerator a.2)) b.2.1.2 b.2.1.1
      else 0 := by
  classical
  unfold pinVertical
  rw [generator_basis]
  split
  · rfl
  · have hz : spinMatrix (0 : Amb n →L[ℝ] Amb n) = 0 := by ext i j; simp [spinMatrix]
    simp [hz, FormCalc.verticalPart, FormCalc.horizontalPart]

/-- The single-rotation source uses only columns at its outgoing site. -/
theorem single_source (U : LiftKernel I J n) (q : Config I n) (V : Config J n)
    (a : LiftLabel J n) (x : LiftLabel I n) :
    pinSource U q V (.inl a) x =
      ∑ ρ : RotPlane n, U q V x (a.1,ρ) *
        FormCalc.verticalPart (V a.1) (spinMatrix (planeGenerator a.2)) ρ.1.2 ρ.1.1 := by
  classical
  change (U q V *ᵥ pinVertical V (pinBasis a)) x = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [vertical_basis_apply]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro Y _ hY
    simp [hY]
  · simp

/-- The structure constants of the rotation-matrix commutator. -/
def planeComm (τ ρ σ : RotPlane n) : ℝ :=
  liftPlaneCoord σ (planeGenerator τ * planeGenerator ρ - planeGenerator ρ * planeGenerator τ)

omit [Fintype I] [Fintype J] in
theorem comm_apply (A B : LiftLabel I n → ℝ) (x : LiftLabel I n) :
    pinComm A B x = ∑ τ : RotPlane n, ∑ ρ : RotPlane n,
      A (x.1,τ) * B (x.1,ρ) * planeComm τ ρ x.2 := by
  classical
  unfold pinComm liftGenerator planeComm
  simp only [Finset.sum_mul, Finset.mul_sum, liftPlaneCoord, spinMatrix,
    sub_apply, sum_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm (f := fun ρ τ : RotPlane n =>
    (A (x.1,τ) • planeGenerator τ * B (x.1,ρ) • planeGenerator ρ)
      (EuclideanSpace.single x.2.1.1 1) x.2.1.2)]
  simp only [mul_apply_eq_comp, smul_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro ρ _
  ring

end

end SigmaModel.PinRotationSource
