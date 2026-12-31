module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Completeness for the Schwartz test topology

A Cauchy sequence converges uniformly in every weighted derivative.
Uniform convergence of consecutive derivatives identifies their
limits as derivatives of the limit function. The weighted limits
then give rapid decrease and convergence in the Schwartz topology.
-/

open Filter Topology
open scoped BoundedContinuousFunction SchwartzMap ContDiff

namespace Phi44.Proofs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def ou_weighted_jet (k n : ℕ) (f : 𝓢(E, F)) :
    E →ᵇ (E [×n]→L[ℝ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ n f x)
    ((continuous_norm.pow k).smul ((f.smooth ⊤).continuous_iteratedFDeriv (by simp)))
    (SchwartzMap.seminorm ℝ k n f) (fun x => by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact f.le_seminorm ℝ k n x)

private theorem ou_weighted_jet_norm_le (k n : ℕ) (f : 𝓢(E, F)) :
    ‖ou_weighted_jet k n f‖ ≤ SchwartzMap.seminorm ℝ k n f := by
  apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr
  intro x
  change ‖‖x‖ ^ k • iteratedFDeriv ℝ n f x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact f.le_seminorm ℝ k n x

/-- A weighted spatial derivative as a bounded continuous function. -/
public noncomputable def ou_weighted_jet_clm (k n : ℕ) :
    𝓢(E, F) →L[ℝ] (E →ᵇ (E [×n]→L[ℝ] F)) :=
  SchwartzMap.mkCLMtoNormedSpace (D := E) (E := F) (G := E →ᵇ (E [×n]→L[ℝ] F))
    (σ := RingHom.id ℝ) (ou_weighted_jet k n)
    (fun f g => by
      apply BoundedContinuousFunction.ext
      intro x
      change ‖x‖ ^ k • iteratedFDeriv ℝ n ((f : E → F) + (g : E → F)) x =
        ‖x‖ ^ k • iteratedFDeriv ℝ n f x + ‖x‖ ^ k • iteratedFDeriv ℝ n g x
      rw [iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt, smul_add])
    (fun c f => by
      apply BoundedContinuousFunction.ext
      intro x
      change ‖x‖ ^ k • iteratedFDeriv ℝ n (c • (f : E → F)) x =
        c • (‖x‖ ^ k • iteratedFDeriv ℝ n f x)
      rw [iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, smul_comm])
    ⟨{(k, n)}, 1, zero_le_one, fun f => by
      rw [Finset.sup_singleton, one_mul]
      change _ ≤ SchwartzMap.seminorm ℝ k n f
      exact ou_weighted_jet_norm_le k n f⟩

/-- The norm of the weighted jet is the corresponding Schwartz seminorm. -/
public theorem ou_weighted_jet_sem_eq (k n : ℕ) (f : 𝓢(E, F)) :
    SchwartzMap.seminorm ℝ k n f = ‖ou_weighted_jet_clm k n f‖ := by
  change _ = ‖ou_weighted_jet k n f‖
  apply le_antisymm _ (ou_weighted_jet_norm_le k n f)
  apply f.seminorm_le_bound ℝ k n (norm_nonneg (ou_weighted_jet k n f))
  intro x
  have hh := BoundedContinuousFunction.norm_coe_le_norm (ou_weighted_jet_clm k n f) x
  change ‖‖x‖ ^ k • iteratedFDeriv ℝ n f x‖ ≤ _ at hh
  rwa [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hh

/-- The locally convex Schwartz topology is complete when the
coefficient space is complete. -/
public theorem ou_schwartz_complete [CompleteSpace F] : CompleteSpace 𝓢(E, F) := by
  classical
  let _ : FirstCountableTopology 𝓢(E, F) := (schwartz_withSeminorms ℝ E F).firstCountableTopology
  let _ : (uniformity 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hC (k n : ℕ) : CauchySeq (fun m => ou_weighted_jet_clm k n (u m)) := by
    let J : 𝓢(E, F) →L[ℝ] (E →ᵇ (E [×n]→L[ℝ] F)) := ou_weighted_jet_clm k n
    let _ : SeminormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
      BoundedContinuousFunction.instSeminormedAddCommGroup
    have hUC : UniformContinuous J :=
      uniformContinuous_of_continuousAt_zero J J.continuous.continuousAt
    exact hUC.comp_cauchySeq hu
  choose w hw using fun k n => cauchySeq_tendsto_of_complete (hC k n)
  have hUni (k n : ℕ) : TendstoUniformly
      (fun m x => ‖x‖ ^ k • iteratedFDeriv ℝ n (u m) x) (w k n : E → E [×n]→L[ℝ] F) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hw k n)
  have hU (n : ℕ) : TendstoUniformly
      (fun m x => iteratedFDeriv ℝ n (u m) x) (w 0 n : E → E [×n]→L[ℝ] F) atTop := by
    simpa only [pow_zero, one_smul] using hUni 0 n
  let e (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
  have hD (n : ℕ) (x : E) : HasFDerivAt (w 0 n : E → E [×n]→L[ℝ] F) (e n (w 0 (n + 1) x)) x := by
    refine hasFDerivAt_of_tendstoUniformly ((e n).isometry.uniformContinuous.comp_tendstoUniformly (hU (n + 1))) ?_
      (fun x => (hU n).tendsto_at x) x
    intro m x
    have hn : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    exact (((u m).smooth ⊤).differentiable_iteratedFDeriv hn x).hasFDerivAt
  let g := fun x => continuousMultilinearCurryFin0 ℝ E F (w 0 0 x)
  have hj (n : ℕ) : iteratedFDeriv ℝ n g = w 0 n := by
    induction n with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact funext fun x => (continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      exact ((e n).symm_apply_eq).mpr (hD n x).fderiv
  have hG : ContDiff ℝ ∞ g :=
    contDiff_of_differentiable_iteratedFDeriv fun n _ => by
      rw [hj n]
      exact fun x => (hD n x).differentiableAt
  have hWeighted (k n : ℕ) (x : E) : w k n x = ‖x‖ ^ k • iteratedFDeriv ℝ n g x := by
    rw [hj n]
    exact tendsto_nhds_unique ((hUni k n).tendsto_at x) ((hU n).tendsto_at x |>.const_smul _)
  let f : 𝓢(E, F) := ⟨g, hG, fun k n => ⟨‖w k n‖, fun x => by
    have hh := BoundedContinuousFunction.norm_coe_le_norm (w k n) x
    rwa [hWeighted, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hh⟩⟩
  have hEq (k n : ℕ) : ou_weighted_jet_clm k n f = w k n := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (hWeighted k n x).symm
  refine ⟨f, ((schwartz_withSeminorms ℝ E F).tendsto_nhds u f).mpr ?_⟩
  rintro ⟨k, n⟩ ε hε
  have hh := hw k n
  rw [← hEq] at hh
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh ε hε
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb := hN m hm
  let _ : SeminormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
    BoundedContinuousFunction.instSeminormedAddCommGroup
  have hd := dist_eq_norm (ou_weighted_jet_clm k n (u m)) (ou_weighted_jet_clm k n f)
  rw [show dist (ou_weighted_jet_clm k n (u m)) (ou_weighted_jet_clm k n f) = _ from hd,
    ← map_sub, ← ou_weighted_jet_sem_eq] at hb
  exact hb

end Phi44.Proofs
