module

public import SigmaModel.Proofs.Drift.FoldedJets.ExactInput
public import SigmaModel.Proofs.Drift.FiniteConditional.Local
public import SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
public import SigmaModel.Proofs.Drift.JetDefects.SquarePath

/-!
# Folded scalar and tensor data for the fixed common-chart conditional
Gaussian computation, L2250–2263.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFiniteConditionalAux DriftJetDefects
open scoped Matrix

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y] [DecidableEq Y]
    (I : SigmaModel.FormalInput (Site s s) Y)
    {κ : Lattice → ℝ} {F : FormClass} (hκ : IsForm F κ) (D : ExactInputData I κ)
    (hP : I.fine = Periods.square s s) (hSym : I.sym = Finset.univ)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet I.sym κ I.poly T) (hd : 0 < d) (hs : 3 ≤ s)

include hκ D hP hSym ha hh hT hjet hd hs in
theorem folded_initial_precision :
    Matrix.of ((T.eval 0).fold I.fine).K +
      (Matrix.of I.ops.avg)ᵀ * Matrix.of I.ops.avg = (Matrix.of I.ops.cov)⁻¹ := by
  have hjet' : IsDriftEnergyJet Finset.univ κ I.poly T := hSym ▸ hjet
  have hk := DriftFiniteJoint.leading_kinetic hd hs hκ ha hh hT hjet'
  rw [hP]
  rw [hk]
  change foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer κ) + _ = _
  rw [← hP, ← D.kinetic]
  exact (precision_split I).symm.trans D.precision

include hκ D hP hSym ha hh hT hjet hd hs in
def conditionalData : Data d (Site s s) Y where
  Q := Matrix.of I.ops.avg
  T := fun t => (T.eval t).fold I.fine
  rows := fun y => by simpa [tsum_fintype] using (D.mass.avg y).tsum_eq
  smoothK := fun x y => fold_scalar_smooth hh hT I.fine x y 2
  smoothF := fun J w => fold_quartic_smooth hh hT I.fine J w 2
  smoothG := fun J w => by
    change ContDiffAt ℝ 2 (fun _ : ℝ => driftFoldTensor I.fine T.G J w) 0
    exact contDiffAt_const
  symm := fold_scalar_symmetric hh hT I.fine
  multiF := fold_quartic_multilinear hh hT I.fine
  multiG := fold_sextic_multilinear hh hT I.fine
  positive := by
    rw [folded_initial_precision I hκ D hP hSym ha hh hT hjet hd hs]
    exact D.covariance.inv

include hκ D hP hSym ha hh hT hjet hd hs in
theorem conditional_cov_zero :
    (conditionalData I hκ D hP hSym ha hh hT hjet hd hs).C 0 = Matrix.of I.ops.cov := by
  unfold Data.C Data.H Data.K
  change (Matrix.of ((T.eval 0).fold I.fine).K +
      (Matrix.of I.ops.avg)ᵀ * Matrix.of I.ops.avg)⁻¹ = Matrix.of I.ops.cov
  rw [folded_initial_precision I hκ D hP hSym ha hh hT hjet hd hs,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.covariance.det_pos.ne')]

end

end SigmaModel.DriftFoldedJets
