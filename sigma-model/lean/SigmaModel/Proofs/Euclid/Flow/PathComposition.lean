module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth pointwise composition on continuous paths, with derivative norm bounds.
The result is used for the variational equation of P2:L2581 and L2635. -/

public section

namespace SigmaModel.EuclidFlowTools

open Filter Set
open scoped Topology

noncomputable section

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise composition by a continuous function on a compact parameter space. -/
def pathCompose (f : E → F) (hf : Continuous f) (u : C(K,E)) : C(K,F) :=
  ⟨fun t => f (u t), hf.comp u.continuous⟩

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem pathCompose_apply (f : E → F) (hf : Continuous f) (u : C(K,E)) (t : K) :
    pathCompose f hf u t = f (u t) := by rfl

private def pathApply (A : C(K,E →L[ℝ] F)) (u : C(K,E)) : C(K,F) :=
  ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩

private theorem norm_pathApply (A : C(K,E →L[ℝ] F)) (u : C(K,E)) :
    ‖pathApply A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((A t).le_opNorm (u t)).trans (mul_le_mul
    (ContinuousMap.norm_coe_le_norm A t) (ContinuousMap.norm_coe_le_norm u t)
    (norm_nonneg (u t)) (norm_nonneg A))

/-- A continuous path of linear maps acts on continuous paths pointwise. -/
def pathApplyCLM : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := by
  let B (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
    LinearMap.mkContinuous
      { toFun := pathApply A
        map_add' := fun u v => by ext t; exact map_add (A t) (u t) (v t)
        map_smul' := fun r u => by ext t; exact map_smul (A t) r (u t) }
      ‖A‖ (norm_pathApply A)
  exact LinearMap.mkContinuous
    { toFun := B
      map_add' := fun A D => by ext u t; rfl
      map_smul' := fun r A => by ext u t; rfl }
    1 (fun A => by
      change ‖B A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)

theorem pathApplyCLM_apply (A : C(K,E →L[ℝ] F)) (u : C(K,E)) (t : K) :
    pathApplyCLM A u t = A t (u t) := by rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem pathCompose_continuous [ProperSpace E] {f : E → F} (hf : Continuous f) :
    Continuous (pathCompose (K := K) f hf) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  have huc := (isCompact_closedBall (0 : E) (‖u‖+1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc _ (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  refine ((ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/2)).mpr fun t => ?_).trans_lt
    (by linarith)
  have hu : u t ∈ Metric.closedBall (0 : E) (‖u‖+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [ContinuousMap.norm_coe_le_norm u t]
  have hv' : v t ∈ Metric.closedBall (0 : E) (‖u‖+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := (norm_sub_norm_le v u).trans (hv.trans_le (min_le_right ..)).le
    linarith [ContinuousMap.norm_coe_le_norm v t]
  have h := ContinuousMap.norm_coe_le_norm (v-u) t
  have he := hdist (v t) hv' (u t) hu (by
    rw [dist_eq_norm]
    exact h.trans_lt (hv.trans_le (min_le_left ..)))
  rw [dist_eq_norm] at he
  exact he.le

theorem pathCompose_hasFDerivAt [ProperSpace E] {f : E → F}
    (hf : ContDiff ℝ 1 f) (u : C(K,E)) :
    HasFDerivAt (pathCompose f hf.continuous)
      (pathApplyCLM (pathCompose (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have huc := (isCompact_closedBall (0 : E) (‖u‖+1)).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds u (lt_min hδ zero_lt_one)] with v hv
  rw [Metric.mem_ball, dist_eq_norm] at hv
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖f (v t) - f (u t) - fderiv ℝ f (u t) (v t-u t)‖ ≤ ε * ‖v-u‖
  have huv : ‖v t-u t‖ ≤ ‖v-u‖ := ContinuousMap.norm_coe_le_norm (v-u) t
  let s := Metric.closedBall (u t) ‖v t-u t‖
  have hus : u t ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
  have hvs : v t ∈ s := by simp [s, Metric.mem_closedBall, dist_eq_norm]
  have hu : u t ∈ Metric.closedBall (0 : E) (‖u‖+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [ContinuousMap.norm_coe_le_norm u t]
  have hbound (w : E) (hw : w ∈ s) : ‖fderiv ℝ f w - fderiv ℝ f (u t)‖ ≤ ε := by
    have hw' : ‖w-u t‖ ≤ ‖v t-u t‖ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hw
    have hwb : w ∈ Metric.closedBall (0 : E) (‖u‖+1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_sub_norm_le w (u t), ContinuousMap.norm_coe_le_norm u t,
        hv.trans_le (min_le_right ..)]
    have he := hdist w hwb (u t) hu (by
      rw [dist_eq_norm]
      exact hw'.trans_lt (huv.trans_lt (hv.trans_le (min_le_left ..))))
    rw [dist_eq_norm] at he
    exact he.le
  let g : E → F := fun w => f w - fderiv ℝ f (u t) w
  have hg (w : E) : HasFDerivAt g (fderiv ℝ f w - fderiv ℝ f (u t)) w :=
    (hf.differentiable one_ne_zero w).hasFDerivAt.sub
      (ContinuousLinearMap.hasFDerivAt _)
  have hh := (convex_closedBall (u t) ‖v t-u t‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hg w).differentiableAt)
    (fun w hw => by rw [(hg w).fderiv]; exact hbound w hw) hus hvs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left huv hε.le)
  convert hh using 1
  congr 1
  dsimp [g]
  rw [map_sub]
  abel

private theorem pathCompose_fderiv [ProperSpace E] {f : E → F}
    (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (pathCompose (K := K) f hf.continuous) =
      pathApplyCLM ∘ pathCompose (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) := by
  funext u
  exact (pathCompose_hasFDerivAt hf u).fderiv

/-- Smoothness of composition on continuous paths, with a proper source space. -/
theorem contDiff_pathCompose [ProperSpace E] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (pathCompose (K := K) f hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (pathCompose_continuous hf.continuous)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h1 := hf.of_le (show 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)
    refine ⟨fun u => (pathCompose_hasFDerivAt h1 u).differentiableAt, by simp, ?_⟩
    rw [pathCompose_fderiv h1]
    exact pathApplyCLM.contDiff.comp (ih (hf.fderiv_right (by simp)))

private theorem norm_iterated_comp_contraction {P Q R : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (L : Q →L[ℝ] R)
    (hL : ∀ q, ‖L q‖ ≤ ‖q‖) {g : P → Q} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (n : ℕ) (p : P) :
    ‖iteratedFDeriv ℝ n (L ∘ g) p‖ ≤ ‖iteratedFDeriv ℝ n g p‖ := by
  have hnorm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hL)
  exact (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp)).trans
    (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (iteratedFDeriv ℝ n g p)))

/-- A uniform bound on the pointwise derivative of order r bounds the derivative
of order r of the path composition operator, in the supremum norm. -/
theorem norm_iteratedFDeriv_pathCompose_le [ProperSpace E] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) (u : C(K,E)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t, ‖iteratedFDeriv ℝ r f (u t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ r (pathCompose f hf.continuous) u‖ ≤ B := by
  induction r generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact (ContinuousMap.norm_le _ hB).mpr hb
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, pathCompose_fderiv (hf.of_le (by simp : 1 ≤
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)))]
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h := ih hd (fun t => by rw [norm_iteratedFDeriv_fderiv]; exact hb t)
    have hL (A : C(K,E →L[ℝ] F)) : ‖pathApplyCLM A‖ ≤ ‖A‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
      exact norm_pathApply A
    let _ : NormedAddCommGroup C(K,E →L[ℝ] F) := inferInstance
    let _ : NormedSpace ℝ C(K,E →L[ℝ] F) := inferInstance
    let _ : NormedAddCommGroup (C(K,E) →L[ℝ] C(K,F)) := inferInstance
    let _ : NormedSpace ℝ (C(K,E) →L[ℝ] C(K,F)) := inferInstance
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (pathCompose (K := K) (fderiv ℝ f) hd.continuous) :=
      contDiff_pathCompose hd
    have hcomp := norm_iterated_comp_contraction
      (P := C(K,E)) (Q := C(K,E →L[ℝ] F)) (R := C(K,E) →L[ℝ] C(K,F))
      pathApplyCLM hL hcd n u
    exact le_trans hcomp h

end
end SigmaModel.EuclidFlowTools
