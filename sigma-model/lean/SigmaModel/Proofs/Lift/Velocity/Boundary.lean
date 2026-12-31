module

public import SigmaModel.Statements.Lift.GaussianBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Topology

/-!
Extending two-jet estimates from the interior of the common chart box
(L4022–L4026). This also handles the total ambient derivatives used in LiftJetLe.
-/

public section

open Set Filter
open scoped Topology
namespace SigmaModel.LiftVelocity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function C² on a closed convex set with nonempty interior has its ambient
two-jet bounded everywhere if it has that bound on the interior. -/
theorem jetLe_of_interior {f : E → F} {S : Set E} {B : ℝ}
    (hS : IsClosed S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hf : ContDiffOn ℝ 2 f S)
    (hB : ∀ j ≤ 2, ∀ x ∈ interior S, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    LiftJetLe 2 S B f := by
  have hnon : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hint
    exact (norm_nonneg _).trans (hB 0 (by omega) x hx)
  have hclosure : closure (interior S) = S :=
    (hconv.closure_interior_eq_closure_of_nonempty_interior hint).trans hS.closure_eq
  have hun : UniqueDiffOn ℝ S := fun x hx =>
    uniqueDiffWithinAt_convex hconv hint (subset_closure hx)
  have hbound (j : ℕ) (hj : j ≤ 2) (x : E) (hx : x ∈ S) :
      ‖iteratedFDerivWithin ℝ j f S x‖ ≤ B := by
    have hcont := hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hun
    have hlim := (hcont x hx).norm.mono interior_subset
    have : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rwa [hclosure])
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hun
      ((hf.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast hj))
      (interior_subset hy)]
    exact hB j hj y hy
  refine ⟨hf, fun j hj x hx => ?_⟩
  interval_cases j
  · simpa only [norm_iteratedFDeriv_zero, norm_iteratedFDerivWithin_zero] using
      hbound 0 (by omega) x hx
  · rw [norm_iteratedFDeriv_one]
    by_cases hd : DifferentiableAt ℝ f x
    · rw [← hd.fderivWithin (hun x hx), ← norm_iteratedFDerivWithin_one _ (hun x hx)]
      exact hbound 1 (by omega) x hx
    · simpa [fderiv_zero_of_not_differentiableAt hd] using hnon
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
    · have hg : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S :=
        hf.fderivWithin hun (by norm_num)
      have hdx := (hg x hx).differentiableWithinAt (by norm_num)
      have hi (y : E) (hy : y ∈ interior S) :
          fderiv ℝ f y = fderivWithin ℝ f S y :=
        ((hf.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).differentiableAt
          (by norm_num)).fderivWithin (hun _ (interior_subset hy)) |>.symm
      have : NeBot (𝓝[interior S] x) := mem_closure_iff_nhdsWithin_neBot.mp
        (by rwa [hclosure])
      have he : fderiv ℝ f x = fderivWithin ℝ f S x :=
        tendsto_nhds_unique_of_eventuallyEq hd.continuousAt.continuousWithinAt
          ((hg.continuousOn x hx).mono interior_subset)
          (by filter_upwards [self_mem_nhdsWithin] with y hy using hi y hy)
      have hh := (hdx.hasFDerivWithinAt.mono interior_subset).congr hi he
      have huni : UniqueDiffWithinAt ℝ (interior S) x :=
        (hun x hx).mono_closure (by rw [hclosure])
      rw [← huni.eq hh hd.hasFDerivAt.hasFDerivWithinAt]
      rw [← norm_iteratedFDerivWithin_one _ (hun x hx),
        norm_iteratedFDerivWithin_fderivWithin hun hx]
      exact hbound 2 (by omega) x hx
    · simpa [fderiv_zero_of_not_differentiableAt hd] using hnon

end SigmaModel.LiftVelocity

