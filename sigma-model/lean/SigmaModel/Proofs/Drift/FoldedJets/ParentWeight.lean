module

public import SigmaModel.Proofs.Drift.FoldedJets.GraphWeight
public import SigmaModel.Proofs.Drift.FoldedJets.ExactInput
public import SigmaModel.Proofs.Drift.FoldedJets.TangentForm
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-!
# The exact parent perturbation is the Step chart weight,
L2219–2229 and L1135.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d) (g : ℝ) (hg : 0 < g)

def parentSpin (x : X) : Sph (d+1) := driftChartSpin (g • v (I.parent x))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem parent_spin_val (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4) (x : X) :
    (parentSpin I v g x : Amb (d+1)) = scaledRef I v g x := by
  have h : ‖g • v (I.parent x)‖^2 = g^2*‖v (I.parent x)‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hn : ‖g • v (I.parent x)‖ < 1 := by
    nlinarith [h,hv (I.parent x),norm_nonneg (g • v (I.parent x))]
  rw [parentSpin, DriftFiniteJoint.chartSpin_val hn, ← out_base_chart _ g (hv _)]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem parent_mean_eq (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4) :
    tangentMean (Matrix.of I.full) (Matrix.of I.ops.cov) (parentSpin I v g)
      (scaledOffset I v g) = scaledMean I v g := by
  funext x
  unfold tangentMean scaledMean
  simp only [parent_spin_val I v g hv, Matrix.of_apply]

omit [DecidableEq Y] in
theorem parent_affine_sample (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (Z : X × Fin (d+1) → ℝ) :
    sampleScaled (parentSpin I v g) (Matrix.of I.full) (Matrix.of I.ops.cov)
      (scaledOffset I v g) Z = parentLin I v g Z + scaledMean I v g := by
  funext x
  rw [Pi.add_apply, parentLin, sample_lin_apply]
  simp [sampleScaled, tangentSample, parent_mean_eq I v g hv, parent_spin_val I v g hv,
    add_comm]

theorem tang_self_zero {n : ℕ} (T : Sph n) : tang (T : Amb n) T = 0 := by
  unfold tang
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem parent_graph_base (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (w : X → Amb (d+1)) (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4) (x : X) :
    graphAmbient (parentSpin I v g) (g • w) x =
      pole d + g • parentBase (v (I.parent x)) g (w x) := by
  unfold graphAmbient
  rw [Pi.smul_apply, parent_spin_val I v g hv, scaledRef, out_base_chart _ g (hv _)]
  exact (parent_base_chart _ g _ (hv _) (hw _)).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
include hg in
theorem parent_ambient_read (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (w : X → Amb (d+1)) (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4)
    (htan : ∀ x, inner ℝ (scaledRef I v g x) (w x) = 0) :
    ambientRead I v g (graphAmbient (parentSpin I v g) (g • w)) =
      (commonProjection I v g w, w) := by
  apply Prod.ext
  · funext x
    simp only [ambientRead, parent_graph_base I v g hv w hw, commonProjection]
    rw [← GaussianCoordinates.tang_apply, map_add, map_smul,
      GaussianCoordinates.tang_apply, show tang (pole d) (pole d) = 0 from
        tang_self_zero (DriftMeanCoordinates.pole d), zero_add, smul_smul,
      inv_mul_cancel₀ hg.ne', one_smul]
    rw [GaussianCoordinates.tang_apply]
  · funext x
    let T := parentSpin I v g
    have hT : (T x : Amb (d+1)) = scaledRef I v g x := parent_spin_val I v g hv x
    let z : Bg.SpinTangent (T x) := ⟨g • w x, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hT,
        real_inner_smul_right, htan x, mul_zero]⟩
    have hp := tangent_graph_projection (T x) z
    change tang (T x : Amb (d+1)) (graphAmbient T (g • w) x) = g • w x at hp
    change g⁻¹ • tang (scaledRef I v g x) (graphAmbient T (g • w) x) = w x
    rw [← hT, hp, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]

include hg in
theorem parent_weight_eq {κ : Lattice → ℝ} (D : ExactInputData I κ) (k : ℕ)
    (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (w : X → Amb (d+1)) (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4)
    (htan : ∀ x, inner ℝ (scaledRef I v g x) (w x) = 0)
    (hcap : ambientCap I v g (graphAmbient (parentSpin I v g) (g • w))) :
    scaledGaussianWeight (parentSpin I v g) (Matrix.of I.full) (Matrix.of I.ops.cov)
      (scaledOffset I v g) g (commonTest I v κ g k) w =
      cutoff k (commonProjection I v g w,w) * Real.exp (parentPhase I v κ g w) := by
  let T := parentSpin I v g
  let C := Matrix.of I.ops.cov
  let A := Matrix.of I.full
  let F := scaledOffset I v g
  let q := graphAmbient T (g • w)
  have hA : Aᵀ * A = C⁻¹ := (full_gram I).trans D.precision
  have hT (x : X) : (T x : Amb (d+1)) = scaledRef I v g x := parent_spin_val I v g hv x
  have hm : tangentMean A C T F = scaledMean I v g := parent_mean_eq I v g hv
  have hr : radialError C T = radialMatrix I v g := by
    ext x y
    unfold radialError radialMatrix
    rw [← D.precision, Matrix.of_apply, hT, hT]
  have ht := TangentGaussian.proof X (RowOf X ⊕ Y) (d+1) T A C D.covariance
  have hform (z : X → Amb (d+1))
      (hz : ∀ x, inner ℝ (T x : Amb (d+1)) (z x) = 0) :
      fieldForm (tangentError A C T) z = -normalForm I v g z := by
    rw [exact_tangent_form A C T hA z hz]
    unfold normalForm normalMatrix mixedScalar
    have hP : C⁻¹ = Matrix.of I.prec := D.precision.symm
    rw [hP]
    simp only [hr,Matrix.of_apply,hT]
  have hread : (fun x => g⁻¹ • readTail (q x)) = parentRead I v g w := by
    funext x
    unfold q T
    rw [parent_graph_base I v g hv w hw, tail_shift, smul_smul, inv_mul_cancel₀ hg.ne',
      one_smul]
    rfl
  have hwt (x : X) : inner ℝ (T x : Amb (d+1)) (w x) = 0 := by rw [hT, htan]
  have hmt := (ht.2.2.2 F (0 : TangentFields T)).1
  rw [graph_weight_read I v κ g k T A C F w q rfl hcap hw ht.2.1]
  dsimp only [q,T]
  rw [parent_ambient_read I v g hg hv w hw htan, hread, hform w hwt,
    hform (tangentMean A C T F) hmt, hm, hr]
  unfold parentPhase affineSquare affineNorm
  congr 2
  ring

end

end SigmaModel.DriftFoldedJets
