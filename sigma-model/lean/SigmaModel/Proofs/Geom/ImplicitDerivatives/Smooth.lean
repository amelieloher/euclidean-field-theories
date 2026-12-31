module

public import SigmaModel.Statements.Geom.Implicit
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Local smoothness of the root in WeightedImplicitDerivatives, P2:L1053. -/

public section

namespace SigmaModel.ImplicitDerivatives

open Filter
open scoped ENat Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The Hessian acts on the unknown coordinates by the derivative of the force. -/
theorem hessian_mulVec (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (v : X → ℝ) :
    implicitHessian F u *ᵥ v = fderiv ℝ F u (v, 0) := by
  classical
  have hv : (v, (0 : Y → ℝ)) =
      ∑ i : X, v i • implicitDirection (Y := Y) (Sum.inl i) := by
    ext
    · simp [implicitDirection, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [implicitDirection, Prod.snd_sum]
  rw [hv, map_sum]
  ext x
  simp only [implicitHessian, Matrix.mulVec, dotProduct, Matrix.of_apply,
    implicitPartial, iteratedFDeriv_one_apply, Function.comp_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Invertibility and local uniqueness in the ball imply a smooth solution branch. -/
theorem smooth_root {r : ℝ} (hr : 0 < r) {U : Set (Y → ℝ)} (hU : IsOpen U)
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (Metric.ball 0 (2 * r) ×ˢ U))
    (z : (Y → ℝ) → X → ℝ)
    (hz : ∀ p ∈ U, z p ∈ Metric.ball 0 r ∧ F (z p, p) = 0 ∧
        ∀ w ∈ Metric.closedBall 0 r, F (w, p) = 0 → w = z p)
    (hA : ∀ p ∈ U, IsUnit (implicitHessian F (z p, p))) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z U := by
  intro p hp
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (z p, p) :=
    hF.contDiffAt ((Metric.isOpen_ball.prod hU).mem_nhds
      ⟨Metric.ball_subset_ball (by linarith) (hz p hp).1, hp⟩)
  let G : ((Y → ℝ) × (X → ℝ)) → X → ℝ := fun u => F (u.2, u.1)
  let e := ContinuousLinearEquiv.prodComm ℝ (Y → ℝ) (X → ℝ)
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (p, z p) :=
    hf.comp (p, z p) e.contDiff.contDiffAt
  let A := implicitHessian F (z p, p)
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (hA p hp)
  let L := (Matrix.toLin'OfInv (Matrix.nonsing_inv_mul A hd)
    (Matrix.mul_nonsing_inv A hd)).toContinuousLinearEquiv
  have hinv : (fderiv ℝ G (p, z p) ∘L
      ContinuousLinearMap.inr ℝ (Y → ℝ) (X → ℝ)).IsInvertible := by
    refine ⟨L, ?_⟩
    ext v x
    have he : fderiv ℝ G (p, z p) =
        (fderiv ℝ F (z p, p)).comp (e : _ →L[ℝ] _) :=
      ((hf.differentiableAt (by simp)).hasFDerivAt.comp (p, z p)
        e.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.comp_apply, he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [show (e : _ →L[ℝ] _) ((0 : Y → ℝ), v) = (v, (0 : Y → ℝ)) by rfl,
      ← hessian_mulVec]
    change L v x = (A *ᵥ v) x
    simp only [L, LinearEquiv.coe_toContinuousLinearEquiv',
      Matrix.toLin'OfInv_apply, Matrix.toLin'_apply]
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hg.contDiffAt_implicitFunction hn hinv
  have hb : ∀ᶠ q in 𝓝 p, hg.implicitFunction hn hinv q ∈ Metric.ball 0 r := by
    apply hs.continuousAt.eventually_mem
    rw [hg.implicitFunction_apply_self]
    exact Metric.isOpen_ball.mem_nhds (hz p hp).1
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hg.eventually_apply_implicitFunction hn hinv, hb, hU.mem_nhds hp]
    with q hq hball hqu
  exact ((hz q hqu).2.2 _ (Metric.ball_subset_closedBall hball)
    (hq.trans (hz p hp).2.1)).symm

end

end SigmaModel.ImplicitDerivatives

