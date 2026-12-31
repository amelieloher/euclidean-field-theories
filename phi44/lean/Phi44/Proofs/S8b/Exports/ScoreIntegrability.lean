module

public import Phi44.Defs.S7.Admissible
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Integrable scores of the retained levels

Bounded second derivatives and the site second moments give the
score integrability used in Proposition 8.22, paper line 2629.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal NNReal

private theorem exports_memLp_comp_lipschitz {Ω E F : Type*} [MeasurableSpace Ω]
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
public theorem exports_sitePartial_memLp {X : Type*} [Fintype X] [DecidableEq X]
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
  have hD : MemLp D 2 μ := exports_memLp_comp_lipschitz hLid hLip
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp_memLp' hD


/-- A Lipschitz score is square-integrable and the bounded Hessian
is integrable for an admissible level energy. -/
public theorem exports_regular_energy_integrability {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} [IsFiniteMeasure μ] {H : TorusField N → ℝ}
    (hH : IsRegularEnergy H) (hL : ∀ i : TorusSite N, MemLp (fun z => z i) 2 μ) :
    (∀ x, MemLp (sitePartial x H) 2 μ) ∧
      ∀ x y, Integrable (fun φ => hessian H φ x y) μ := by
  obtain ⟨C, hC⟩ := hH.2.2.2 2 le_rfl
  have h₂ : ContDiff ℝ 2 H := hH.1.of_le (by simp)
  refine ⟨exports_sitePartial_memLp μ h₂ hC hL, fun x y => ?_⟩
  let v : Fin 2 → TorusField N := fun i => Pi.single (![x, y] i) 1
  have hD : Continuous (fun φ => iteratedFDeriv ℝ 2 H φ) :=
    h₂.continuous_iteratedFDeriv le_rfl
  have hE : Continuous (fun φ => iteratedFDeriv ℝ 2 H φ v) := by fun_prop
  refine (integrable_const C).mono' hE.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  change ‖iteratedFDeriv ℝ 2 H φ v‖ ≤ C
  have hv (i : Fin 2) : ‖v i‖ = 1 := by simp [v, Pi.norm_single]
  simpa only [hv, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ 2 H φ).le_of_opNorm_le (hC φ) v

end Phi44.Proofs
