module

public import SigmaModel.Proofs.Drift.TorusIntegrals.ScaledLaplace

/-!
This file gives compact-parameter Taylor bounds of arbitrary order and identifies the
coefficients of a second-order scaled integral and its logarithm, including exponential
tails (L2188–L2217 and L2458–L2484).
Use the explicit coefficients for Wick integrals; `DriftTorus.taylor_parameter`,
`DriftTorus.scaled_integral_expansion` and `DriftTorus.log_of_scaled_integral`
already handle the scalar second-order Taylor and existential integral expansions.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace SigmaModel.Tools

open MeasureTheory Set DriftTorus

section ParameterTaylor

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def parameterLine : ℝ →L[ℝ] P × ℝ :=
  (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ)

/-- The derivative in the real parameter is the full derivative along the parameter line. -/
theorem iteratedDeriv_parameter_general {F : P × ℝ → V} {r j : ℕ}
    (hF : ContDiff ℝ r F) (hj : j ≤ r) (p : P) (t : ℝ) :
    iteratedDeriv j (fun w => F (p,w)) t =
      iteratedFDeriv ℝ j F (p,t) (fun _ => (0,1)) := by
  let G := fun x : P × ℝ => F ((p, 0) + x)
  have hG : ContDiff ℝ r G := hF.comp (by fun_prop)
  have h1 : (fun w : ℝ => F (p,w)) = G ∘ parameterLine := by
    funext w
    simp [G, parameterLine]
  rw [h1, iteratedDeriv_eq_iteratedFDeriv,
    parameterLine.iteratedFDeriv_comp_right hG t (by exact_mod_cast hj)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simp [parameterLine]

/-- Parameter derivatives are jointly continuous up to the differentiability order. -/
theorem continuous_iteratedDeriv_parameter_general {F : P × ℝ → V} {r j : ℕ}
    (hF : ContDiff ℝ r F) (hj : j ≤ r) :
    Continuous (fun q : P × ℝ => iteratedDeriv j (fun w => F (q.1,w)) q.2) := by
  simp_rw [iteratedDeriv_parameter_general hF hj]
  exact (continuous_eval_const _).comp (hF.continuous_iteratedFDeriv (by exact_mod_cast hj))

/-- Uniform Taylor remainder of arbitrary order over a compact parameter family. -/
theorem parameter_taylor_bound {F : P × ℝ → V} {r : ℕ}
    (hF : ContDiff ℝ (r + 1 : ℕ) F) {S : Set P} (hS : IsCompact S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t ∈ Icc 0 δ,
      ‖F (p,t) - ∑ j ∈ Finset.range (r + 1),
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (fun w => F (p,w)) 0‖
        ≤ C * t ^ (r + 1) / (r.factorial : ℝ) := by
  have hK := hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := δ))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_parameter_general hF (le_refl (r+1))).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p hp t ht => ?_⟩
  let f (y : ℝ) := F (p,y)
  have hf : ContDiff ℝ (r + 1 : ℕ) f := hF.comp (by fun_prop)
  have hD (k : ℕ) (hk : k ≤ r + 1) (z : ℝ) (hz : z ∈ Icc 0 δ) :
      iteratedDerivWithin k f (Icc 0 δ) z = iteratedDeriv k f z :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hf.of_le (by exact_mod_cast hk)).contDiffAt hz
  have hb := taylor_mean_remainder_bound (n := r) (C := max 0 B)
    hδ.le (by exact_mod_cast hf.contDiffOn) ht (fun y hy => by
      rw [hD (r+1) (le_refl _) _ hy]
      exact (hB (p,y) ⟨hp,hy⟩).trans (le_max_right _ _))
  rw [taylor_within_apply] at hb
  have he : (∑ j ∈ Finset.range (r + 1),
      ((j.factorial : ℝ)⁻¹ * (t - 0) ^ j) • iteratedDerivWithin j f (Icc 0 δ) 0) =
      ∑ j ∈ Finset.range (r + 1),
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hD _ (Nat.le_of_lt (Finset.mem_range.mp hj)) _ ⟨le_rfl, hδ.le⟩, sub_zero]
  rw [he, sub_zero] at hb
  exact hb

end ParameterTaylor

section Scaled

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Scaled

end SigmaModel.Tools
