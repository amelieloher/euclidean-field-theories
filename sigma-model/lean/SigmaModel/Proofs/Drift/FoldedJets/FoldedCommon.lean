module

public import SigmaModel.Proofs.Drift.FoldedJets.FoldedSetup
public import SigmaModel.Proofs.Drift.FoldedJets.HomogeneousDerivative
import all SigmaModel.Proofs.Drift.FoldedJets.CoordinateGrowth

/-!
# Common Gaussian coefficients at a fixed external field,
L2257–2263.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets.FoldedSetup

open DriftFiniteJoint DriftFiniteConditionalAux
open scoped Matrix

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

def commonSample (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :=
  commonLin z + commonMean D.I v

def noiseTail (z : Site s s × Fin (d+1) → ℝ) (i : Site s s × Fin d) : ℝ :=
  z (i.1,i.2.succ)

def jointCoeff (j : ℕ) (v : Y → Amb d) (z : Site s s × Fin d → ℝ) : ℝ :=
  driftFiniteCoeff j (fun t => driftFiniteJointAction D.data.Q (D.data.T t) t (D.data.u 0 v z) v)

theorem common_sample_tangent (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    ∀ x, inner ℝ (pole d) (D.commonSample v z x) = 0 := by
  have hA : ((Matrix.of D.I.full)ᵀ * Matrix.of D.I.full).PosDef := by
    rw [full_gram D.I,D.exactData.precision]
    exact D.exactData.covariance.inv
  intro x
  rw [commonSample, ← common_sample D.I v z]
  exact scaled_sample_tangent commonRef (Matrix.of D.I.full) (Matrix.of D.I.ops.cov)
    (commonOffset (X := Site s s) v) D.exactData.covariance hA z x

theorem common_sample_coordinates (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    (fun x => readTail (D.commonSample v z x)) = D.data.u 0 v (noiseTail z) := by
  funext x
  unfold commonSample Data.u Data.P
  rw [common_sample_read D.I v z, D.cov_zero]
  rfl

theorem common_phase_start (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    commonPhase D.I v D.κ 0 (D.commonSample v z) = 0 ∧
    deriv (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) 0 = 0 := by
  let w := D.commonSample v z
  have h : (fun g => commonPhase D.I v D.κ g w) =
      fun g => commonTime D.I v D.κ w (g^2) := by
    funext g
    exact common_phase_time D.I v w (D.common_sample_tangent v z) g
  have h0 := common_time_zero D.I v D.form D.exactData D.fine w (D.common_sample_tangent v z)
  have hc : ContDiff ℝ 1 (commonTime D.I v D.κ w) := common_time_smooth D.I v D.κ w
  constructor
  · change commonPhase D.I v D.κ 0 w = 0
    rw [congrFun h 0,zero_pow (by decide : 2 ≠ 0)]
    exact h0
  · change deriv (fun g => commonPhase D.I v D.κ g w) 0 = 0
    rw [h]
    have hder := ((hc.differentiable (by norm_num) (0^2)).hasDerivAt.comp 0
      (hasDerivAt_pow 2 (0:ℝ))).deriv
    simp at hder
    exact hder

theorem common_phase_coeff (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ)
    (k : Fin 3) (hk : k.val ≠ 0) :
    driftFiniteCoeff (2*k.val) (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) =
      driftFiniteCoeff k.val (coarseTime D.I v) - D.jointCoeff k.val v (noiseTail z) -
        driftFiniteCoeff k.val (scaledArea v) := by
  let w := D.commonSample v z
  have h : (fun g => commonPhase D.I v D.κ g w) =
      fun g => commonTime D.I v D.κ w (g^2) := by
    funext g
    exact common_phase_time D.I v w (D.common_sample_tangent v z) g
  rw [h, square_composition_coeff _ (common_time_smooth D.I v D.κ w) k]
  have hc := common_time_coeff D.I v D.form D.fine w D.side D.polyBound D.rate D.localJet
    (D.sym ▸ D.energyJet) D.data.rows k.val (by have := k.isLt; omega)
  dsimp only at hc
  rw [D.common_sample_coordinates v z] at hc
  exact hc

theorem common_phase_odd (v : Y → Amb d) (z : Site s s × Fin (d+1) → ℝ) :
    iteratedDeriv 3 (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) 0 = 0 := by
  let f (g : ℝ) := commonPhase D.I v D.κ g (D.commonSample v z)
  have h : ∀ g, f g = commonTime D.I v D.κ (D.commonSample v z) (g^2) :=
    fun g => common_phase_time D.I v _ (D.common_sample_tangent v z) g
  have hf : ContDiff ℝ 3 f := by
    rw [funext h]
    exact (common_time_smooth D.I v D.κ _).comp (contDiff_id.pow 2)
  have he : (fun g => f ((-1:ℝ)*g)) = f := by
    funext g
    simp [h]
  have hh := derivative_scale f 3 hf (-1)
  rw [he] at hh
  norm_num [smul_eq_mul] at hh
  linarith

end

end SigmaModel.DriftFoldedJets.FoldedSetup
