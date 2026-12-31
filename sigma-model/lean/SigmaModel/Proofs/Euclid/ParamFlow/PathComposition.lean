module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

/-! Smooth superposition on continuous paths on compact time intervals.
Used for the parameter-dependent ordinary integral equation, P2:L2625–2635. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter
open scoped Topology

noncomputable section

variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous field of bounded linear maps acts pointwise on paths. -/
def pathLinear (A : C(T, E →L[ℝ] F)) : C(T,E) →L[ℝ] C(T,F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => A t (v t), A.continuous.clm_apply v.continuous⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp } ‖A‖ (fun v => by
    change ‖(⟨fun t => A t (v t), A.continuous.clm_apply v.continuous⟩ : C(T,F))‖ ≤ _
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
    intro t
    exact ((A t).le_opNorm (v t)).trans
      (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _)))

@[simp] theorem pathLinear_apply (A : C(T, E →L[ℝ] F)) (v : C(T,E)) (t : T) :
    pathLinear A v t = A t (v t) := rfl

/-- The map sending a continuous field to its pointwise action is bounded linear. -/
def pathLinearCLM : C(T,E →L[ℝ] F) →L[ℝ] (C(T,E) →L[ℝ] C(T,F)) :=
  LinearMap.mkContinuous
    { toFun := fun A : C(T,E →L[ℝ] F) => pathLinear A
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        simp
      map_smul' := by
        intro r A
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        simp }
    1 (fun A => by
      change ‖pathLinear A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound (pathLinear A) (norm_nonneg A)
      intro v
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro t
      simpa only [pathLinear_apply] using
        ((A t).le_opNorm (v t)).trans
          (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t)
            (norm_nonneg _) (norm_nonneg _)))

/-- Smooth composition with a continuous path: the first derivative is pointwise. -/
theorem hasFDerivAt_pathComp [FiniteDimensional ℝ E] (f : C(E,F))
    (hf : ContDiff ℝ 1 f) (u : C(T,E)) :
    HasFDerivAt f.comp
      (pathLinear ((⟨fderiv ℝ f, hf.continuous_fderiv (by norm_num)⟩ :
        C(E, E →L[ℝ] F)).comp u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := hf.continuous_fderiv (by norm_num)
  have hu := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous
      hc.continuousOn) ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hu
  filter_upwards [Metric.ball_mem_nhds (0 : C(T,E)) (lt_min zero_lt_one hδ)] with v hv
  have hv' : ‖v‖ < min 1 δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  change ‖f (u t + v t) - f (u t) - fderiv ℝ f (u t) (v t)‖ ≤ ε * ‖v‖
  let g : E → F := fun x => f x - fderiv ℝ f (u t) x
  have hd (x : E) : HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f (u t)) x :=
    ((hf.differentiable (by norm_num) x).hasFDerivAt).sub
      (fderiv ℝ f (u t)).hasFDerivAt
  have hvt : ‖v t‖ ≤ min 1 δ := (v.norm_coe_le_norm t).trans hv'.le
  have hbound (x : E) (hx : x ∈ Metric.closedBall (u t) (min 1 δ)) :
      ‖fderiv ℝ f x - fderiv ℝ f (u t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply hδ'
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hx' : ‖x - u t‖ ≤ min 1 δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      calc
        ‖x‖ ≤ ‖x - u t‖ + ‖u t‖ := norm_le_norm_sub_add _ _
        _ ≤ ‖u‖ + 1 := by linarith [min_le_left (1 : ℝ) δ, u.norm_coe_le_norm t]
    · simpa [Metric.mem_closedBall, dist_zero_right] using
        (u.norm_coe_le_norm t).trans (le_add_of_nonneg_right zero_le_one)
    · exact (Metric.mem_closedBall.mp hx).trans (min_le_right _ _)
  have h := (convex_closedBall (u t) (min 1 δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (le_min zero_le_one hδ.le))
    (show u t + v t ∈ Metric.closedBall (u t) (min 1 δ) by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hvt)
  have h' : g (u t + v t) - g (u t) =
      f (u t + v t) - f (u t) - fderiv ℝ f (u t) (v t) := by
    simp only [g, map_add]
    abel
  rw [h'] at h
  refine h.trans ?_
  rw [show u t + v t - u t = v t by abel]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) hε.le

/-- Smooth postcomposition on continuous maps with compact source. -/
theorem contDiff_pathComp [FiniteDimensional ℝ E] (f : C(E,F))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (f.comp : C(T,E) → C(T,F)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
      exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun u => (hasFDerivAt_pathComp f (hf.of_le (by simp)) u).differentiableAt,
        by simp, ?_⟩
      let df : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩
      have hdf : ContDiff ℝ (⊤ : ℕ∞) df := hf.fderiv_right (by simp)
      have h := ih df hdf
      have heq : fderiv ℝ (f.comp : C(T,E) → C(T,F)) =
          fun u => pathLinearCLM (df.comp u) := by
        funext u
        exact (hasFDerivAt_pathComp f (hf.of_le (by simp)) u).fderiv
      rw [heq]
      exact pathLinearCLM.contDiff.comp h

end

end SigmaModel.EuclidParamFlowTools
