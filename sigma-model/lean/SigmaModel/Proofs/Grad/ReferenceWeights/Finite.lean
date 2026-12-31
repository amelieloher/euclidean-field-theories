module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Folding
public import SigmaModel.Proofs.Obs.Fold.Periodisation
public import SigmaModel.Proofs.Grad.ReferenceWeights.Stability

/-! Finite reference weights and trace estimates, P2:L3238 and P2:L3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold
open scoped Matrix

noncomputable section

theorem actual_fold {s : Schedule} {hs : s.Valid} {φ : ℝ → ℝ}
    {I : IncomingTower s hs true} {C : Fin s.J → Lattice → Lattice → ℝ} {a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hsmall : D*(D/(s.L : ℝ)) ≤ 1/2)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (C i)) a D (D/g.L))
    (hf : ∀ i : Fin s.J, let g := s.grid hs true i
      foldKernel (Periods.square g.fine g.fine).lift (Periods.square g.coarse g.coarse).proj
        (g.liftP φ (C i)) = g.P φ (I i).K) :
    ∀ i : Fin (s.J+1), planeFold (s.sideAt true i) (referencePlaneWeights s hs φ C i) =
      referenceWeights s hs φ I i := by
  intro i
  induction i using Fin.induction with
  | zero =>
    simp only [referenceWeights, referencePlaneWeights, Fin.induction_zero, planeFold,
      ObsFold.fold_one]
    exact ObsTrace.kerOne_matrix
  | succ i ih =>
    let g := s.grid hs true i
    let W := referencePlaneWeights s hs φ C i.castSucc
    have h := fold_push (hT i).legal (hT i).exactSide
      (AbsBound.of_weighted ha (fun _ _ => by positivity) (hT i).bound)
      (AbsBound.of_weighted ha latticeDistance_nonneg
        (weights_state ha hD hsmall hT i.castSucc).bound)
      (hT i).covariant (weights_state ha hD hsmall hT i.castSucc).invariant
    change planeFold g.coarse (planeWeightPush s.L (g.liftP φ (C i)) W) = _
    rw [show s.L = g.L from rfl, h, hf i]
    have hw : planeFold g.fine W = referenceWeights s hs φ I i.castSucc := ih
    rw [hw]
    rfl

theorem actual_positive {s : Schedule} {hs : s.Valid} {φ : ℝ → ℝ}
    (I : IncomingTower s hs true) (i : Fin (s.J+1)) :
    (referenceWeights s hs φ I i).PosSemidef := by
  induction i using Fin.induction with
  | zero => simpa only [referenceWeights, Fin.induction_zero] using Matrix.PosSemidef.one
  | succ i ih =>
    change (pushWeight s.L ((s.grid hs true i).P φ (I i).K)
      (referenceWeights s hs φ I i.castSucc)).PosSemidef
    exact push_posSemidef (X := (s.grid hs true i).X) (Y := (s.grid hs true i).Y)
        s.L ((s.grid hs true i).P φ (I i).K) ih

theorem fold_absolute_row {R : ℕ} [NeZero R] {W : Lattice → Lattice → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (hW : KernelLe latticeDistance a W M M) (x : Site R R) :
    ∑ y, |planeFold R W x y| ≤ M := by
  let T := Periods.square R R
  have he (y : Lattice) : ‖W (T.lift x) y‖ ≤ Real.exp (a*latticeDistance (T.lift x) y) *
      ‖W (T.lift x) y‖ := le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha (latticeDistance_nonneg _ _)))
  have hs := (hW.1 (T.lift x)).1.of_nonneg_of_le (fun _ => norm_nonneg _) he
  have hb := Tools.fold_abs_row_bound T.lift T.proj W x ⟨hs,
    (hs.tsum_le_tsum he (hW.1 (T.lift x)).1).trans (hW.1 (T.lift x)).2⟩
  simpa only [planeFold, tsum_fintype, Real.norm_eq_abs] using hb.2

end
end SigmaModel.GradReferenceWeights
