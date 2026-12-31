module

public import SigmaModel.Proofs.Lift.Equivariance.Completion
public import SigmaModel.Proofs.Lift.Equivariance.HorizontalAlgebra

/-! LiftOneHorizontal, L3997–L3998 and L4009–L4014. -/

public section

open scoped Matrix
namespace SigmaModel.LiftOneProof

open Bg

private noncomputable def rawVelocity {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n) (x : AuxFine D)
    (α : LiftLabel (AuxCoarse D) n) : Amb n :=
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let z := D.chart.coordinates q V
  let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
  let w := liftInverseScalar P m (D.chart.perturbation V) f D.order z
  let u := -(fderiv ℝ (fun y => D.chart.openRead V y x) z w)
  u

private theorem uncut_horizontal {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n) (x : AuxFine D)
    (α : LiftLabel (AuxCoarse D) n) :
    ∃ u : Amb n, inner ℝ (q x : Amb n) u = 0 ∧ ∀ τ,
      D.uncutCorrection q V (x, τ) α = liftPlaneCoord τ (spinGenerator (q x) u) := by
  obtain ⟨ht, he⟩ := generator_proj (q x) (rawVelocity D q V x α)
  exact ⟨_, ht, fun τ => by rw [he]; rfl⟩

end SigmaModel.LiftOneProof

namespace SigmaModel

open LiftOneProof Bg

theorem LiftOneHorizontal.proof : LiftOneHorizontal.Stmt := by
  classical
  intro n L inst D φ hL hg hb hs
  refine ⟨uncut_horizontal D, ?_⟩
  intro X i hT q V x α
  dsimp only
  have hsmall : (L : ℝ) ≤ Real.log D.strength ^ 14 := by
    linarith only [hs, show (0 : ℝ) ≤ L by positivity]
  let q' := completeQ D X i x q V
  let V' := completeV D X i x V
  let x' := auxAnchor D X i x
  have hx : q' x' = q x := completeQ_anchor D X i hg hsmall x q V
  let χ := X.liftCutoff D.grid D.strength D.nextStrength i x q V
  let a (j : AuxCoarse D) : ℝ := if pull D X i x j = α.1 then χ else 0
  let v (j : AuxCoarse D) := rawVelocity D q' V' x' (j, α.2)
  obtain ⟨u, hu, he⟩ := horizontal_combination (q x) v a
  refine ⟨u, hu, fun τ => ?_⟩
  change (D.kernel X i q V - prediction D X i) (x, τ) α = _
  rw [kernel_entry]
  change χ * (∑ j, if pull D X i x j = α.1 then
    liftPlaneCoord τ (spinGenerator (q' x') (v j)) else 0) = _
  rw [hx, ← he τ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : pull D X i x j = α.1 <;> simp [a, hj]

end SigmaModel

