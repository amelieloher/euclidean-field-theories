module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Directional second derivatives for HarmonicZonal and HarmonicChartTrace

Differentiating two tensor slots implements the Euclidean contraction used at L3381–L3383
and the graph-chart calculation at L3496–L3498.
-/

public section

namespace SigmaModel.Bg.HarmonicsZonal

open Filter Finset
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_multilinear
    (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    {f f' : ι → ℝ → E} {x : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t => A (fun i => f i t))
      (∑ i, A (Function.update (fun j => f j x) i (f' i x))) x := by
  have h := HasFDerivAt.multilinear_comp (f := A) (fun i => (hf i).hasFDerivAt)
  simpa [HasFDerivAt.hasDerivAt, ContinuousMultilinearMap.toContinuousLinearMap] using
    h.hasDerivAt

/-- The ordered pairs of differentiated slots, including the second derivative in one slot. -/
theorem deriv_deriv_diagonal (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    {f f' : ℝ → E} {x : ℝ} {a : E} (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' a x) :
    deriv (deriv (fun t => A (fun _ => f t))) x =
      ∑ i, ∑ j, A (Function.update (Function.update (fun _ => f x) i (f' x)) j
        (if j = i then a else f' x)) := by
  have heq : deriv (fun t => A (fun _ => f t)) =ᶠ[𝓝 x]
      fun t => ∑ i, A (Function.update (fun _ => f t) i (f' t)) := by
    filter_upwards [hf] with t ht
    exact (hasDerivAt_multilinear A (f := fun _ => f) (f' := fun _ => f') fun _ => ht).deriv
  rw [heq.deriv_eq]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  let g (j : ι) (t : ℝ) := if j = i then f' t else f t
  let g' (j : ι) (_ : ℝ) := if j = i then a else f' x
  have hg (j : ι) : HasDerivAt (g j) (g' j x) x := by
    by_cases hj : j = i
    · simpa [g, g', hj] using hf'
    · simpa [g, g', hj] using hf.self_of_nhds
  have hu (t : ℝ) : (fun j => g j t) = Function.update (fun _ => f t) i (f' t) := by
    funext j
    simp [g, Function.update_apply]
  simpa only [hu, g'] using hasDerivAt_multilinear A hg

end SigmaModel.Bg.HarmonicsZonal
