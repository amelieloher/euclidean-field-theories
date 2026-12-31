module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Inclusion of test functions into Schwartz space

On a fixed compact support, a Schwartz seminorm is controlled by one
derivative seminorm. The test-function topology then gives the inclusion.
-/

open Metric Set TopologicalSpace
open scoped Distributions NNReal SchwartzMap

namespace Phi44Eps.Proofs.RandomDistribution

private noncomputable def compactToSchwartz (K : Compacts Space) :
    𝓓_{K}(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) := by
  let F : 𝓓_{K}(Space, ℝ) →ₗ[ℝ] 𝓢(Space, ℝ) :=
    { toFun := fun f => f.hasCompactSupport.toSchwartzMap f.contDiff
      map_add' := fun _ _ => SchwartzMap.ext fun _ => rfl
      map_smul' := fun _ _ => SchwartzMap.ext fun _ => rfl }
  refine ⟨F, WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℝ Space ℝ ⊤ K) (schwartz_withSeminorms ℝ Space ℝ)
    F ?_⟩
  intro i
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : Space)
  let R : ℝ≥0 := ⟨max r 0, le_max_right _ _⟩
  refine ⟨{i.2}, R ^ i.1, ?_⟩
  intro f
  rw [Seminorm.comp_apply, Finset.sup_singleton, smul_apply]
  have hFam : schwartzSeminormFamily ℝ Space ℝ i = SchwartzMap.seminorm ℝ i.1 i.2 := by
    obtain ⟨k, n⟩ := i
    exact SchwartzMap.schwartzSeminormFamily_apply ℝ Space ℝ k n
  rw [hFam]
  refine SchwartzMap.seminorm_le_bound ℝ i.1 i.2 (F f) (by positivity) ?_
  intro x
  change ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 f x‖ ≤ _
  by_cases hx : x ∈ (K : Set Space)
  · have hxR : ‖x‖ ≤ (R : ℝ) := by
      exact (by simpa only [mem_closedBall, dist_zero_right] using hr hx : ‖x‖ ≤ r).trans
        (le_max_left _ _)
    change _ ≤ (↑R ^ i.1 : ℝ) * _
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxR _)
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
      (norm_nonneg _) (by positivity)
  · rw [f.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
    positivity

/-- Inclusion of smooth compactly supported tests into real Schwartz space. -/
public noncomputable def testToSchwartz :
    𝓓((⊤ : Opens Space), ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  TestFunction.limitCLM ℝ (fun u => u.hasCompactSupport.toSchwartzMap u.contDiff)
    (fun K _ => compactToSchwartz K) (fun _ _ _ => SchwartzMap.ext fun _ => rfl)

public theorem testToSchwartz_apply (u : 𝓓((⊤ : Opens Space), ℝ)) (x : Space) :
    testToSchwartz u x = u x := by
  rw [testToSchwartz]
  rfl

end Phi44Eps.Proofs.RandomDistribution
