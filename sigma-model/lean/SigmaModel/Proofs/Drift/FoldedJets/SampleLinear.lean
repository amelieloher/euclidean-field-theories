module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledFields
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import SigmaModel.Proofs.Exp.TransferBound.Jacobian

/-!
# Smooth affine Gaussian sample in the scaled parent graph
L2219–2229. The covariance is kept fixed in the ambient coordinates.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {d : ℕ}

def noiseRead (x : X) : (X × Fin (d+1) → ℝ) →L[ℝ] Amb (d+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (x,i))

def sampleLin (T : X → Amb (d+1)) :
    (X × Fin (d+1) → ℝ) →L[ℝ] (X → Amb (d+1)) :=
  ∑ x, (ContinuousLinearMap.single ℝ (fun _ : X => Amb (d+1)) x).comp
    ((tangL (T x)).comp (noiseRead x))

omit [AddCommGroup X] in
theorem sample_lin_apply (T : X → Amb (d+1)) (z : X × Fin (d+1) → ℝ) (x : X) :
    sampleLin T z x = tang (T x) (WithLp.toLp 2 fun i => z (x,i)) := by
  classical
  unfold sampleLin
  rw [_root_.sum_apply, Finset.sum_apply, Finset.sum_eq_single x]
  · simp [noiseRead, GaussianCoordinates.tang_apply]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

theorem tangent_linear_smooth {n : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (tangL (n := n)) := by
  unfold tangL
  exact contDiff_const.sub
    (((innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).contDiff).smulRight contDiff_id)

omit [AddCommGroup X] in
theorem sample_lin_smooth {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun T : X → Amb (d+1) => sampleLin T) := by
  unfold sampleLin
  apply ContDiff.sum
  intro x _
  apply ContDiff.clm_comp contDiff_const
  apply ContDiff.clm_comp _ contDiff_const
  exact tangent_linear_smooth.comp (contDiff_apply _ _ x)

variable (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def parentLin (g : ℝ) := sampleLin (scaledRef I v g)

omit [Fintype Y] in
theorem parent_lin_smooth {r : ℕ∞} : ContDiff ℝ r (parentLin I v) :=
  sample_lin_smooth.comp (contDiff_pi.mpr fun x => scaled_ref_smooth I v x)

theorem parent_sample_scaled (Z : X × Fin (d+1) → ℝ) (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4) (x : X) :
    pathChart I
      (legValue (pole d) (fun y => liftTail (v y))
        (fun x => WithLp.toLp 2 fun i => Z (x,i))) x g =
      g • (parentLin I v g Z x + scaledMean I v g x) := by
  unfold pathChart
  rw [path_mean_scaled I v _ g hg, parentLin, sample_lin_apply]
  have h : pathRef I
      (legValue (pole d) (fun y => liftTail (v y))
        (fun x => WithLp.toLp 2 fun i => Z (x,i))) x g = scaledRef I v g x :=
    (path_out_chart v _ g (I.parent x)).trans (out_base_chart _ g (hg _)).symm
  rw [h, smul_add]
  exact add_comm _ _

end

end SigmaModel.DriftFoldedJets
