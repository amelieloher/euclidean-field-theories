module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Regularity and covariance of the coordinate score, used for the
integration by parts and mode estimates at paper lines 3314–3322. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal NNReal

private theorem memLp_comp_lipschitz {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} {f : Ω → E} (hf : MemLp f p μ) {D : E → F} {K : ℝ≥0}
    (hLip : LipschitzWith K D) : MemLp (D ∘ f) p μ := by
  let D₀ (z : E) := D z - D 0
  have hLip₀ : LipschitzWith K D₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (D x - D 0) (D y - D 0) ≤ _
    rw [dist_sub_right]
    exact hLip.dist_le_mul x y
  have hm : MemLp (D₀ ∘ f) p μ := hLip₀.comp_memLp (sub_self _) hf
  have hc : MemLp (fun _ : Ω => D 0) p μ := memLp_const _
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun x =>
    sub_add_cancel (D (f x)) (D 0))).mp (hm.add hc)

/-- Bounded second derivatives give square-integrable coordinate
derivatives under any finite law with square-integrable coordinates. -/
public theorem coupling_sitePartial_memLp {X : Type*} [Fintype X] [DecidableEq X]
    (μ : Measure (X → ℝ)) [IsFiniteMeasure μ] {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) {C : ℝ} (hC : ∀ z, ‖iteratedFDeriv ℝ 2 H z‖ ≤ C)
    (hL : ∀ i : X, MemLp (fun z : X → ℝ => z i) 2 μ) (i : X) :
    MemLp (sitePartial i H) 2 μ := by
  let D := fderiv ℝ H
  have hd : Differentiable ℝ D := (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hnorm (z : X → ℝ) : ‖fderiv ℝ D z‖ ≤ C := by
    change ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ C
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hC z
  have hLip : LipschitzWith (Real.toNNReal C) D :=
    lipschitzWith_of_nnnorm_fderiv_le hd (fun z => by
      exact_mod_cast (show ‖fderiv ℝ D z‖ ≤ (Real.toNNReal C : ℝ) from (Real.coe_toNNReal C hc).symm ▸ hnorm z))
  have hLid : MemLp (id : (X → ℝ) → (X → ℝ)) 2 μ := memLp_pi_iff.mpr hL
  have hD : MemLp D 2 μ := memLp_comp_lipschitz hLid hLip
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp_memLp' hD

/-- Invariance of a differentiable energy under a coordinate permutation
transports its gradient by the same permutation. -/
public theorem coupling_sitePartial_permutation {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Differentiable ℝ H) (σ : Equiv.Perm X)
    (h : ∀ z, H (z ∘ σ) = H z) (z : X → ℝ) (i : X) :
    sitePartial i H (z ∘ σ) = sitePartial (σ i) H z := by
  let S : (X → ℝ) →L[ℝ] (X → ℝ) := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : X => ℝ)
    σ.symm).toContinuousLinearMap
  have hS (z' : X → ℝ) : S z' = z' ∘ σ := by
    funext x
    simp [S, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hcomp : H ∘ S = H := by funext z'; exact (congrArg H (hS z')).trans (h z')
  have hd := (hH (S z)).hasFDerivAt.comp z S.hasFDerivAt
  rw [hcomp] at hd
  have he := DFunLike.congr_fun (hd.fderiv) (Pi.single (σ i) (1 : ℝ))
  have hs : S (Pi.single (σ i) (1 : ℝ)) = Pi.single i 1 := by
    rw [hS]
    funext x
    simp only [Function.comp_apply, Pi.single_apply, σ.injective.eq_iff]
  change sitePartial (σ i) H z = fderiv ℝ H (S z) (S (Pi.single (σ i) (1 : ℝ))) at he
  rw [hS z, hs] at he
  exact he.symm

end Phi44.Proofs
