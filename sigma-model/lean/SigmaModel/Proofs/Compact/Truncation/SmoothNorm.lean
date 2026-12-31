module

public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth composition with a norm (P2:L901–905)
A scalar function constant near the origin removes the norm singularity.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.Compact

theorem smooth_norm_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ENat)) f) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ t, 0 ≤ t → t < r → f t = 0) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : E => f ‖z‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ v : E in 𝓝 (0 : E), ‖v‖ < r :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
    filter_upwards [h] with v hv
    exact hzero _ (norm_nonneg _) hv
  · exact hf.contDiffAt.comp z (contDiffAt_norm ℝ hz)

end SigmaModel.Compact
