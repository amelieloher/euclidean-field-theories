module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Common chart for `DriftFiniteJointLaplace`

The chart, its even action, and polynomial Taylor coefficients at L2188–L2199,
L2217, and L2249–L2262.

Copied from this repository (sigma-model),
`SigmaModel/Proofs/Drift/FiniteExpansion/Chart.lean`.

-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftFiniteJoint

/-- A graph chart inner product separates the pole coordinate from the tangent directions. -/
theorem chart_inner {d : ℕ} (u v : Amb d) :
    inner ℝ (driftChart u) (driftChart v) =
      Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) + inner ℝ u v := by
  simp only [driftChart, PiLp.inner_apply]
  rw [Fin.sum_univ_succ]
  simp [mul_comm]

theorem chart_norm {d : ℕ} {v : Amb d} (hv : ‖v‖ < 1) : ‖driftChart v‖ = 1 := by
  have hnn : 0 ≤ (1 : ℝ) - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have he := chart_inner v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← pow_two, Real.sq_sqrt hnn] at he
  nlinarith [norm_nonneg (driftChart v)]

theorem chartSpin_val {d : ℕ} {v : Amb d} (hv : ‖v‖ < 1) :
    ((driftChartSpin v : Sph (d + 1)) : Amb (d + 1)) = driftChart v := by
  simp [driftChartSpin, chart_norm hv]

/-- When the site labels are summed, the inserted derivatives give the ordinary
Taylor coefficient on the diagonal. -/
theorem derivative_diag {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (f : (X → Amb d) → ℝ) (v : X → Amb d) :
    (driftDerivative (m := m) f).diag v = iteratedFDeriv ℝ m f 0 (fun _ => v) := by
  let D := iteratedFDeriv ℝ m f 0
  change (∑ I : Fin m → X, D (fun i => Pi.single (I i) (v (I i)))) = D (fun _ => v)
  have h := D.map_sum (fun (_ : Fin m) (x : X) => Pi.single x (v x))
  rw [LinearMap.sum_single_apply] at h
  exact h.symm

/-- The diagonal Taylor coefficient can be computed by differentiation along the line. -/
theorem ray_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (v : E) :
    iteratedFDeriv ℝ n (fun t : ℝ => f (t • v)) 0 (fun _ => 1) =
      iteratedFDeriv ℝ n f 0 (fun _ => v) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨U, hU, hU₀, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ (0 : E)), Set.univ_inter] at hfu
  have hgs : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have hpre : (0 : ℝ) ∈ g ⁻¹' U := by simpa only [Set.mem_preimage, map_zero] using hU₀
  have hf' : ContDiffAt ℝ n f (g 0) := by simpa only [map_zero] using hf
  have hg : ContDiffAt ℝ n (f ∘ g) 0 := hf'.comp 0 g.contDiff.contDiffAt
  have h := g.iteratedFDerivWithin_comp_right hfu hU.uniqueDiffOn hgs.uniqueDiffOn
    (x := 0) (by simpa only [map_zero] using hU₀) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hgs.uniqueDiffOn hg hpre] at h
  rw [map_zero, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf hU₀] at h
  have he := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ =>
    D (fun _ => 1)) h
  simpa only [g, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using he

noncomputable section

end

end SigmaModel.DriftFiniteJoint
