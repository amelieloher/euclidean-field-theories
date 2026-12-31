module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Polynomial jet growth for a scaled-coordinate readout, L2219–2236.
The compactness argument adapts sigma-model,
SigmaModel/Proofs/Drift/Finite/PartitionLaplace.lean.

-/

public section

namespace SigmaModel.DriftFoldedJets

open LiftFlatScore

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
theorem continuous_vector_parameter_jet (f : E × ℝ → W) (j : ℕ)
    (hf : ContDiff ℝ j f) :
    Continuous (fun p => iteratedDeriv j (fun t => f (p,t)) 0) := by
  let L : ℝ →L[ℝ] E × ℝ := (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)
  have h (p : E) : (fun t : ℝ => f (p,t)) = (fun u => f ((p,0) + u)) ∘ L := by
    funext t
    simp [L]
  simp_rw [h, iteratedDeriv_eq_iteratedFDeriv]
  have he (p : E) : iteratedFDeriv ℝ j ((fun u => f ((p,0) + u)) ∘ L) 0 (fun _ => 1) =
      iteratedFDeriv ℝ j f (p,0) (fun _ => (0,1)) := by
    have hp : ContDiff ℝ j (fun u => f ((p,0) + u)) := hf.comp (by fun_prop)
    rw [L.iteratedFDeriv_comp_right hp _ le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  simp_rw [he]
  exact ((continuous_eval_const _).comp (hf.continuous_iteratedFDeriv le_rfl)).comp
    (by fun_prop)

private theorem derivative_scale (f : ℝ → W) (j : ℕ) (hf : ContDiff ℝ j f) (a : ℝ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j • iteratedDeriv j f 0 := by
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  change iteratedDeriv j (f ∘ L) 0 = _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [L.iteratedFDeriv_comp_right hf _ le_rfl]
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j f 0 (fun _ => a • (1:ℝ)) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

theorem coordinate_growth (f : E × ℝ → W) (r m : ℕ) (hf : ContDiff ℝ r f)
    (hscale : ∀ p (a : ℝ), 0 < a → ∀ t, f (a • p,t) = a^m • f (p,a*t)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p, JetAt r (fun t => f (p,t)) 0 (B*(1+‖p‖)^(m+r)) := by
  classical
  have hc (j : Fin (r+1)) := continuous_vector_parameter_jet f j.val
    (hf.of_le (by exact_mod_cast (show j.val ≤ r by omega)))
  choose A hA using fun j => (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (hc j).continuousOn
  let B := 1 + ∑ j : Fin (r+1), max 0 (A j)
  have hB : 1 ≤ B := by
    unfold B
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  refine ⟨B,hB,fun p => ⟨(hf.comp (by fun_prop)).contDiffAt, ?_⟩⟩
  intro j hj
  let R := 1+‖p‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg p]
  let u := R⁻¹ • p
  have hu : u ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul,
      div_le_one hR]
    dsimp [R]
    linarith
  have hs : (fun t => f (p,t)) = fun t => R^m • f (u,R*t) := by
    funext t
    rw [← hscale u R hR]
    simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
  have hfu : ContDiff ℝ j (fun t => f (u,t)) :=
    (hf.of_le (by exact_mod_cast hj)).comp (by fun_prop)
  have hcomp : ContDiff ℝ j (fun t => f (u,R*t)) := hfu.comp (by fun_prop)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hs,
    iteratedDeriv_fun_const_smul hcomp.contDiffAt, derivative_scale _ j hfu,
    smul_smul, ← pow_add, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR _)]
  have hb : ‖iteratedDeriv j (fun t => f (u,t)) 0‖ ≤ B := by
    let i : Fin (r+1) := ⟨j,by omega⟩
    exact (hA i u hu).trans ((le_max_right 0 (A i)).trans
      ((Finset.single_le_sum (fun k _ => le_max_left 0 (A k)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)))
  calc
    _ ≤ R^(m+j) * B := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = B * R^(m+j) := mul_comm _ _
    _ ≤ B * R^(m+r) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR1 (Nat.add_le_add_left hj m)) (zero_le_one.trans hB)

end SigmaModel.DriftFoldedJets
